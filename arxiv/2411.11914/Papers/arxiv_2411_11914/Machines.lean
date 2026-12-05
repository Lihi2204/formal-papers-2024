module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hansen Shieh, Michael Yang, Ashley Yu,
   "Stack-Sorting with Dotted-Pattern-Avoiding Stacks", arXiv:2411.11914 (v2),
   https://arxiv.org/abs/2411.11914. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11914.Runs

/-!
# The `2\dot{1}` Machine: Sortability and Fixed Points

Characterizations and enumerations of permutations in `Equiv.Perm (Fin n)` sorted by the
`2\dot{1}` machine `s ∘ s_{2\dot{1}}` and fixed points of the `2\dot{1}` machine, following
Section 4 of *Stack-Sorting with Dotted-Pattern-Avoiding Stacks* (`arXiv:2411.11914v2`), proved
under standard Lean axioms.

## Main declarations

- **Machine-sortable permutations**: `twoDotOneMachine_eq_one_iff` (Lemma 4.1) and
  `card_twoDotOneMachine_sortable` (Theorem 4.2, enumerated by `2 ^ (n - 1)` for `1 ≤ n`).
- **Fixed points**: `twoDotOneMachine_fixed_iff` (Lemma 4.3), the OEIS A007476 sequence
  `a007476` with `a007476_zero`, `a007476_one`, `a007476_add_two` and concrete evaluations
  `a007476_two` through `a007476_five`, and `card_twoDotOneMachine_fixed` (Theorem 4.4).

## Source correspondence

Corresponds to `machines.tex` (`arXiv:2411.11914v2`):
- Lemma 4.1 (`machines.tex:3-7`): `twoDotOneMachine_eq_one_iff`.
- Theorem 4.2 (`machines.tex:11-15`): `card_twoDotOneMachine_sortable`.
- Lemma 4.3 (`machines.tex:19-29`): `twoDotOneMachine_fixed_iff`.
- Theorem 4.4 (`machines.tex:33-51`): `a007476`, `card_twoDotOneMachine_fixed`.
-/

public section

namespace Papers.arxiv_2411_11914

/-! ### 1. Characterization of `2\dot{1}`-machine-sortable permutations -/

section MachineSortable

private lemma strictMono_perm_eq_one {n : ℕ} {f : Equiv.Perm (Fin n)} (hf : StrictMono f) :
    f = 1 := by
  have hle : ∀ (g : Equiv.Perm (Fin n)), StrictMono g → ∀ i : Fin n, i.val ≤ (g i).val := by
    intro g hg ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt
        (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk)) (hg (Fin.lt_def.mpr (Nat.lt_succ_self k))))
  have hsymm : StrictMono f.symm := fun a b hab ↦ by
    by_contra h
    exact not_lt_of_ge (by simpa using hf.monotone (not_lt.mp h)) hab
  ext i
  exact le_antisymm (by simpa using hle f.symm hsymm (f i)) (hle f hf i)

private lemma eq_revPerm_of_strictAnti {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : StrictAnti σ) :
    σ = Fin.revPerm := by
  have hf : StrictMono (Fin.revPerm * σ : Equiv.Perm (Fin n)) := fun a b hab ↦ by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.revPerm_apply]
    exact Fin.rev_lt_rev.mpr (hσ hab)
  have h1 := strictMono_perm_eq_one hf
  rw [Equiv.Perm.ext_iff]
  intro i
  have hi := congrArg (fun p : Equiv.Perm (Fin n) ↦ p i) h1
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Equiv.Perm.one_apply] at hi
  rw [Fin.revPerm_apply]
  exact (Fin.rev_rev (σ i)).symm.trans (congrArg Fin.rev hi)

/-- A permutation `ω` is sorted by the `2\dot{1}` machine if and only if
`twoDotOneStackSort ω = Fin.revPerm`. -/
theorem twoDotOneMachine_eq_one_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    twoDotOneMachine ω = 1 ↔ twoDotOneStackSort ω = Fin.revPerm := by
  rw [twoDotOneMachine_def, Equiv.Perm.stackSort_eq_one_iff_avoidsPattern_perm231,
    Equiv.Perm.avoidsPattern_perm231_iff]
  cases n with
  | zero => exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ i ↦ i.elim0⟩
  | succ m =>
    set σ := twoDotOneStackSort ω
    have hlast : σ (Fin.last m) = 0 := twoDotOneStackSort_apply_last ω
    constructor
    · intro h231
      refine eq_revPerm_of_strictAnti fun i j hij ↦ ?_
      rcases lt_trichotomy (σ j) (σ i) with hlt | heq | hgt
      · exact hlt
      · exact absurd (σ.injective heq) (ne_of_gt hij)
      · exfalso
        by_cases hj : j = Fin.last m
        · rw [hj, hlast] at hgt; exact Fin.not_lt_zero (σ i) hgt
        · have hjk : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) hj
          have h0lt : σ (Fin.last m) < σ i := by
            rw [hlast]
            exact lt_of_le_of_ne (Fin.zero_le _) fun h0 ↦
              ne_of_lt (lt_trans hij hjk) (σ.injective (h0.symm.trans hlast.symm))
          exact h231 i j (Fin.last m) hij hjk ⟨h0lt, hgt⟩
    · intro hrev i j k hij _ hpat
      rw [hrev, Fin.revPerm_apply, Fin.revPerm_apply] at hpat
      exact lt_asymm (Fin.rev_lt_rev.mpr hij) hpat.2

/-! ### 2. Enumeration of `2\dot{1}`-machine-sortable permutations -/

private def splitBlocks {α : Type*} : α → List α → List Bool → List (List α)
  | x, [], _ => [[x]]
  | x, _ :: _, [] => [[x]]
  | x, y :: ys, true :: bs => [x] :: splitBlocks y ys bs
  | x, y :: ys, false :: bs =>
    match splitBlocks y ys bs with
    | [] => [[x]]
    | r :: rs => (x :: r) :: rs

private lemma splitBlocks_ne_nil {α : Type*} (x : α) (xs : List α) (bs : List Bool) :
    splitBlocks x xs bs ≠ [] := by
  cases xs with
  | nil => simp [splitBlocks]
  | cons y ys =>
    cases bs with
    | nil => simp [splitBlocks]
    | cons b bs' =>
      cases b with
      | false => simp only [splitBlocks]; cases splitBlocks y ys bs' <;> simp
      | true => simp [splitBlocks]

private lemma splitBlocks_mem_ne_nil {α : Type*} (x : α) (xs : List α) (bs : List Bool) :
    ∀ r ∈ splitBlocks x xs bs, r ≠ [] := by
  induction xs generalizing x bs with
  | nil => simp [splitBlocks]
  | cons y ys ih =>
    cases bs with
    | nil => simp [splitBlocks]
    | cons b bs' =>
      intro r hr; cases b <;> simp only [splitBlocks] at hr
      · cases hsb : splitBlocks y ys bs' with
        | nil => exact absurd hsb (splitBlocks_ne_nil y ys bs')
        | cons r₀ rs₀ =>
          rcases List.mem_cons.mp (hsb ▸ hr) with rfl | hr'
          · exact List.cons_ne_nil _ _
          · exact ih y bs' r (hsb ▸ List.mem_cons_of_mem r₀ hr')
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact List.cons_ne_nil _ _
        · exact ih y bs' r hr'

private lemma splitBlocks_flatten {α : Type*} (x : α) (xs : List α) (bs : List Bool)
    (hlen : bs.length = xs.length) :
    (splitBlocks x xs bs).flatten = x :: xs := by
  induction xs generalizing x bs with
  | nil => simp [splitBlocks]
  | cons y ys ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      have hlen' : bs'.length = ys.length := by simpa using hlen
      cases b with
      | true =>
        simp only [splitBlocks, List.flatten_cons, List.singleton_append]
        rw [ih y bs' hlen']
      | false =>
        simp only [splitBlocks]
        cases hsb : splitBlocks y ys bs' with
        | nil => exact absurd hsb (splitBlocks_ne_nil y ys bs')
        | cons r₀ rs₀ =>
          have hfl := ih y bs' hlen'; rw [hsb, List.flatten_cons] at hfl
          simp [List.flatten_cons, hfl]

private lemma splitBlocks_injective {α : Type*} (x : α) (xs : List α) {bs₁ bs₂ : List Bool}
    (h1 : bs₁.length = xs.length) (h2 : bs₂.length = xs.length)
    (heq : splitBlocks x xs bs₁ = splitBlocks x xs bs₂) : bs₁ = bs₂ := by
  induction xs generalizing x bs₁ bs₂ with
  | nil => cases bs₁ <;> cases bs₂ <;> simp at h1 h2 ⊢
  | cons y ys ih =>
    cases bs₁ with
    | nil => simp at h1
    | cons b₁ bs₁' =>
      cases bs₂ with
      | nil => simp at h2
      | cons b₂ bs₂' =>
        have h1' : bs₁'.length = ys.length := by simpa using h1
        have h2' : bs₂'.length = ys.length := by simpa using h2
        cases b₁ <;> cases b₂ <;> simp only [splitBlocks] at heq
        · cases hsb1 : splitBlocks y ys bs₁' with
          | nil => exact absurd hsb1 (splitBlocks_ne_nil y ys bs₁')
          | cons r₁ rs₁ =>
            cases hsb2 : splitBlocks y ys bs₂' with
            | nil => exact absurd hsb2 (splitBlocks_ne_nil y ys bs₂')
            | cons r₂ rs₂ =>
              rw [hsb1, hsb2] at heq; cases heq; rw [ih y h1' h2' (hsb1.trans hsb2.symm)]
        · cases hsb1 : splitBlocks y ys bs₁' with
          | nil => exact absurd hsb1 (splitBlocks_ne_nil y ys bs₁')
          | cons r₁ rs₁ =>
            rw [hsb1] at heq; cases heq
            exact absurd rfl (splitBlocks_mem_ne_nil y ys bs₁' _ (hsb1 ▸ List.mem_cons_self))
        · cases hsb2 : splitBlocks y ys bs₂' with
          | nil => exact absurd hsb2 (splitBlocks_ne_nil y ys bs₂')
          | cons r₂ rs₂ =>
            rw [hsb2] at heq; cases heq
            exact absurd rfl (splitBlocks_mem_ne_nil y ys bs₂' _ (hsb2 ▸ List.mem_cons_self))
        · rw [List.cons.injEq] at heq; rw [ih y h1' h2' heq.2]

private lemma splitBlocks_surjective {α : Type*} (x : α) (xs : List α) (rs : List (List α))
    (hne : ∀ r ∈ rs, r ≠ []) (hfl : rs.flatten = x :: xs) :
    ∃ bs : List Bool, bs.length = xs.length ∧ splitBlocks x xs bs = rs := by
  induction xs generalizing x rs with
  | nil =>
    cases rs with
    | nil => simp at hfl
    | cons r rs' =>
      cases r with
      | nil => exact absurd rfl (hne [] List.mem_cons_self)
      | cons a r' =>
        simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hfl
        rcases hfl with ⟨rfl, hnil⟩
        obtain ⟨rfl, hrs'⟩ := List.append_eq_nil_iff.mp hnil
        cases rs' with
        | nil => exact ⟨[], rfl, by simp [splitBlocks]⟩
        | cons r₂ rs₂ =>
          cases r₂ with
          | nil => exact absurd rfl (hne [] (by simp))
          | cons _ _ => simp at hrs'
  | cons y ys ih =>
    cases rs with
    | nil => simp at hfl
    | cons r rs' =>
      cases r with
      | nil => exact absurd rfl (hne [] List.mem_cons_self)
      | cons a r' =>
        simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hfl
        rcases hfl with ⟨rfl, htail⟩
        cases r' with
        | nil =>
          obtain ⟨bs', hlen', hsb'⟩ :=
            ih y rs' (fun u hu ↦ hne u (List.mem_cons_of_mem _ hu)) (by simpa using htail)
          exact ⟨true :: bs', by simp [hlen'], by simp [splitBlocks, hsb']⟩
        | cons z r'' =>
          simp only [List.cons_append, List.cons.injEq] at htail
          rcases htail with ⟨hzy, htail'⟩; subst hzy
          have hne' : ∀ u ∈ (z :: r'') :: rs', u ≠ [] := fun u hu ↦ by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact List.cons_ne_nil _ _
            · exact hne u (List.mem_cons_of_mem _ hu')
          obtain ⟨bs', hlen', hsb'⟩ :=
            ih z ((z :: r'') :: rs') hne' (by simp [List.flatten_cons, htail'])
          exact ⟨false :: bs', by simp [hlen'], by simp [splitBlocks, hsb']⟩

private lemma getLast_le_of_pairwise_gt {α : Type*} [LinearOrder α] {r : List α}
    (hr : r ≠ []) (hpw : r.Pairwise (· > ·)) : ∀ x ∈ r, r.getLast hr ≤ x := by
  induction r with
  | nil => exact absurd rfl hr
  | cons a t ih =>
    cases t with
    | nil => intro x hx; rw [List.mem_singleton.mp hx]; exact le_refl _
    | cons b t' =>
      intro x hx; rw [List.getLast_cons (List.cons_ne_nil b t')]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_of_lt ((List.pairwise_cons.mp hpw).1 _ (List.getLast_mem _))
      · exact ih (List.cons_ne_nil b t') (List.pairwise_cons.mp hpw).2 x hx'

private lemma valleyRuns_map_reverse_of_pairwise_gt {α : Type*} [LinearOrder α]
    (rs : List (List α)) (hne : ∀ r ∈ rs, r ≠ []) (hpw : rs.flatten.Pairwise (· > ·)) :
    valleyRuns (rs.map List.reverse).flatten = rs.map List.reverse := by
  have hfl := List.pairwise_flatten.mp hpw
  refine valleyRuns_eq_of_decomp (rs.map List.reverse) ?_ ?_ ?_
  · intro r hr; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    exact List.reverse_ne_nil_iff.mpr (hne u hu)
  · intro i hi x hx
    have hi' : i < rs.length := by simpa using hi
    simpa [List.head_reverse] using getLast_le_of_pairwise_gt (hne _ (List.getElem_mem hi'))
      (hfl.1 _ (List.getElem_mem hi')) x (by simpa using hx)
  · intro i j hij hj
    have hj' : j < rs.length := by simpa using hj
    have hi' : i < rs.length := lt_trans hij hj'
    simpa [List.head_reverse] using List.pairwise_iff_getElem.mp hfl.2 i j hi' hj' hij
      _ (List.getLast_mem (hne _ (List.getElem_mem hi')))
      _ (List.getLast_mem (hne _ (List.getElem_mem hj')))

private lemma perm_flatten_map_reverse {α : Type*} (rs : List (List α)) :
    (rs.map List.reverse).flatten.Perm rs.flatten := by
  induction rs with
  | nil => simp
  | cons r rs' ih => exact (List.reverse_perm r).append ih

private lemma pairwise_gt_toWord_revPerm (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)).toWord.Pairwise (· > ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [Equiv.Perm.getElem_toWord, Equiv.Perm.getElem_toWord, Fin.revPerm_apply, Fin.revPerm_apply]
  exact Fin.rev_lt_rev.mpr (Fin.lt_def.mpr hij)

/-- The permutations in `Equiv.Perm (Fin n)` sorted by the `2\dot{1}` machine are enumerated by
`2 ^ (n - 1)` for every `n ≥ 1`. -/
theorem card_twoDotOneMachine_sortable (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ twoDotOneMachine ω = 1)).card =
      2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hrev_ne : (Fin.revPerm : Equiv.Perm (Fin (m + 1))).toWord ≠ [] := fun h ↦ by
      have := congrArg List.length h; simp at this
    cases hrev : (Fin.revPerm : Equiv.Perm (Fin (m + 1))).toWord with
    | nil => exact absurd hrev hrev_ne
    | cons x xs =>
      have hxs_len : xs.length = m := by
        have := congrArg List.length hrev; simp at this; exact this.symm
      have hpw_rev : (x :: xs).Pairwise (· > ·) := hrev ▸ pairwise_gt_toWord_revPerm (m + 1)
      have hperm_rev : (x :: xs).Perm (List.finRange (m + 1)) :=
        hrev ▸ (Fin.revPerm : Equiv.Perm (Fin (m + 1))).perm_toWord_finRange
      have hcomp : (List.reverse ∘ List.reverse : List (Fin (m + 1)) → List (Fin (m + 1))) = id :=
        funext List.reverse_reverse
      let mkPerm : (Fin m → Bool) → Equiv.Perm (Fin (m + 1)) := fun b ↦
        let rs := splitBlocks x xs (List.ofFn b)
        Equiv.Perm.ofWord (rs.map List.reverse).flatten
          (((perm_flatten_map_reverse rs).trans
            (by rw [splitBlocks_flatten x xs (List.ofFn b) (by simp [hxs_len])])).trans hperm_rev)
      have hvr_mk : ∀ b : Fin m → Bool,
          valleyRuns (mkPerm b).toWord = (splitBlocks x xs (List.ofFn b)).map List.reverse := by
        intro b; simp only [mkPerm, Equiv.Perm.toWord_ofWord]
        refine valleyRuns_map_reverse_of_pairwise_gt _ (splitBlocks_mem_ne_nil x xs _) ?_
        rw [splitBlocks_flatten x xs (List.ofFn b) (by simp [hxs_len])]; exact hpw_rev
      have hcard_bool : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
        simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
      rw [← hcard_bool]
      refine (Finset.card_bij (fun b _ ↦ mkPerm b) ?_ ?_ ?_).symm
      · intro b _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (twoDotOneMachine_eq_one_iff (mkPerm b)).mpr ?_⟩
        apply Equiv.Perm.toWord_injective
        rw [toWord_twoDotOneStackSort, hvr_mk b, List.map_map, hcomp, List.map_id,
          splitBlocks_flatten x xs (List.ofFn b) (by simp [hxs_len]), ← hrev]
      · intro b₁ _ b₂ _ heq
        have hvr := congrArg (fun ω : Equiv.Perm (Fin (m + 1)) ↦ valleyRuns ω.toWord) heq
        rw [hvr_mk b₁, hvr_mk b₂] at hvr
        have hrev2 := congrArg (List.map List.reverse) hvr
        simp only [List.map_map, hcomp, List.map_id] at hrev2
        exact List.ofFn_injective (splitBlocks_injective x xs (by simp [hxs_len])
          (by simp [hxs_len]) hrev2)
      · intro ω hω
        rw [Finset.mem_filter] at hω
        have hss : twoDotOneStackSort ω = Fin.revPerm := (twoDotOneMachine_eq_one_iff ω).mp hω.2
        let rs := (valleyRuns ω.toWord).map List.reverse
        have hne_rs : ∀ r ∈ rs, r ≠ [] := fun r hr ↦ by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
          exact List.reverse_ne_nil_iff.mpr (valleyRuns_ne_nil_of_mem hu)
        obtain ⟨bs, hlen_bs, hsb⟩ := splitBlocks_surjective x xs rs hne_rs
          (by rw [← hrev, ← hss, toWord_twoDotOneStackSort])
        let b : Fin m → Bool := fun i ↦ bs[i.val]'(by omega)
        have hofFn : List.ofFn b = bs :=
          List.ext_getElem (by simp [hlen_bs, hxs_len]) fun k hk _ ↦ by simp [b]
        refine ⟨b, Finset.mem_univ _, Equiv.Perm.toWord_injective ?_⟩
        simp only [mkPerm, Equiv.Perm.toWord_ofWord, hofFn, hsb, rs, List.map_map, hcomp,
          List.map_id, flatten_valleyRuns]

end MachineSortable

/-! ### 3. Characterization of fixed points of the `2\dot{1}` machine -/

section FixedPointCharacterization

private def IsValleyFixed {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  (∀ r ∈ valleyRuns w, r.Pairwise (· < ·)) ∧
    ∀ (i : ℕ) (hi : i + 1 < (valleyRuns w).length),
      ∀ x ∈ (valleyRuns w)[i],
        x < (valleyRuns w)[i + 1].getLast (valleyRuns_ne_nil_of_mem (List.getElem_mem hi))

private lemma head_dropWhile_false {α : Type*} (p : α → Bool) {l : List α} {q : α} {qs : List α}
    (h : l.dropWhile p = q :: qs) : p q = false := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [List.dropWhile_cons] at h
    cases hpa : p a <;> simp only [hpa] at h
    · cases h; exact hpa
    · exact ih h

private lemma valleyRuns_lt_of_append_last {α : Type*} [LinearOrder α] {l : List α}
    {init : List (List α)} {v : α} {vs : List α} (h : valleyRuns l = init ++ [v :: vs]) :
    ∀ x ∈ init.flatten, v < x := by
  suffices ∀ n (l : List α) (init : List (List α)), l.length ≤ n →
      valleyRuns l = init ++ [v :: vs] → ∀ x ∈ init.flatten, v < x from
    this l.length l init (le_refl _) h
  intro n; induction n with
  | zero =>
    intro l init hl heq
    cases l with | nil => simp at heq | cons _ _ => simp at hl
  | succ n ih =>
    intro l init hl heq
    cases l with
    | nil => simp at heq
    | cons a as =>
      rw [valleyRuns_cons] at heq
      cases init with
      | nil => simp
      | cons r₀ init' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        cases hdw : as.dropWhile (a ≤ ·) with
        | nil => rw [hdw, valleyRuns_nil] at htail; simp at htail
        | cons q qs =>
          have hqa : q < a := lt_of_not_ge (of_decide_eq_false
            (head_dropWhile_false (fun z ↦ decide (a ≤ z)) hdw))
          have hqlen : (q :: qs).length ≤ n := by
            have hle := List.length_dropWhile_le (fun z ↦ decide (a ≤ z)) as
            rw [hdw] at hle; simp only [List.length_cons] at hle hl ⊢; omega
          rw [hdw] at htail
          have hih := ih (q :: qs) init' hqlen htail
          have hv_le_q : v ≤ q := by
            cases init' with
            | nil =>
              rw [valleyRuns_cons, List.nil_append, List.cons.injEq] at htail
              exact le_of_eq (List.cons.inj htail.1).1.symm
            | cons r₁ init'' =>
              have hq_mem : q ∈ (r₁ :: init'').flatten := by
                rw [valleyRuns_cons, List.cons_append, List.cons.injEq] at htail
                rw [← htail.1]
                exact List.mem_flatten.mpr ⟨_, List.mem_cons_self, List.mem_cons_self⟩
              exact le_of_lt (hih q hq_mem)
          intro x hx
          rcases List.mem_append.mp hx with hx0 | hx'
          · rcases List.mem_cons.mp hx0 with rfl | hxt
            · exact lt_of_le_of_lt hv_le_q hqa
            · have hax : a ≤ x :=
                of_decide_eq_true (@List.mem_takeWhile_imp _ (fun z ↦ decide (a ≤ z)) as x hxt)
              exact lt_of_le_of_lt hv_le_q (lt_of_lt_of_le hqa hax)
          · exact hih x hx'

private lemma stackSort_reverse_eq_self_iff {α : Type*} [LinearOrder α]
    {u : List α} (hu : u.Nodup) :
    u.reverse.stackSort = u ↔ u.Pairwise (· < ·) := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u' m ih =>
    have hu'_nd : u'.Nodup := (List.nodup_append.mp hu).1
    constructor
    · intro h
      obtain ⟨L, M, R, hsp⟩ := List.splitMax_ne_nil (by simp : (u' ++ [m]).reverse ≠ [])
      have hss := List.stackSort_eq_of_splitMax hsp
      rw [h] at hss
      have hM : M = m := by simpa using congrArg List.getLast? hss.symm
      subst M
      have hdecomp : L ++ m :: R = m :: u'.reverse := by
        simpa [List.reverse_append] using List.splitMax_append_eq hsp
      have hL : L = [] := by
        cases L with
        | nil => rfl
        | cons a L' =>
          simp only [List.cons_append, List.cons.injEq] at hdecomp
          exact absurd (hdecomp.1 ▸ List.splitMax_left_lt hsp (x := a) List.mem_cons_self)
            (lt_irrefl m)
      subst L
      simp only [List.nil_append, List.cons.injEq] at hdecomp
      have hR : R = u'.reverse := hdecomp.2
      subst R
      simp only [List.stackSort_nil, List.nil_append] at hss
      rw [List.pairwise_append]
      exact ⟨(ih hu'_nd).mp (List.append_inj_left' hss rfl).symm, List.pairwise_singleton _ _,
        fun x hx y hy ↦ by
          rw [List.mem_singleton.mp hy]
          exact List.splitMax_right_lt_of_nodup (List.nodup_reverse.mpr hu) hsp
            (List.mem_reverse.mpr hx)⟩
    · intro hpw
      rw [List.pairwise_append] at hpw
      have hrev : (u' ++ [m]).reverse = [] ++ m :: u'.reverse := by simp
      rw [hrev, List.stackSort_append_max_append [] u'.reverse m (by simp)
        (fun x hx ↦ le_of_lt (hpw.2.2 x (List.mem_reverse.mp hx) m List.mem_cons_self)),
        List.stackSort_nil, List.nil_append, (ih hu'_nd).mpr hpw.1]

private lemma getLast_strictMono_of_adj {α : Type*} [LinearOrder α]
    (rs : List (List α)) (hne : ∀ r ∈ rs, r ≠ [])
    (hadj : ∀ (i : ℕ) (hi : i + 1 < rs.length),
      ∀ x ∈ rs[i], x < rs[i + 1].getLast (hne _ (List.getElem_mem hi)))
    {i j : ℕ} (hij : i < j) (hj : j < rs.length) :
    rs[i].getLast (hne _ (List.getElem_mem (lt_trans hij hj))) <
      rs[j].getLast (hne _ (List.getElem_mem hj)) := by
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ k ih =>
    have hstep := hadj k hj _ (List.getLast_mem (hne _ (List.getElem_mem (Nat.lt_of_succ_lt hj))))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
    · exact lt_trans (ih hlt (Nat.lt_of_succ_lt hj)) hstep
    · exact hstep

private theorem stackSort_flatten_map_reverse_valleyRuns_eq_iff {α : Type*} [LinearOrder α]
    {w : List α} (hw : w.Nodup) :
    (((valleyRuns w).map List.reverse).flatten).stackSort = w ↔ IsValleyFixed w := by
  suffices ∀ n (w : List α), (valleyRuns w).length = n → w.Nodup →
      ((((valleyRuns w).map List.reverse).flatten).stackSort = w ↔ IsValleyFixed w) from
    this (valleyRuns w).length w rfl hw
  intro n; induction n with
  | zero =>
    intro w hlen _
    have hvr : valleyRuns w = [] := List.eq_nil_of_length_eq_zero hlen
    have hw_nil : w = [] := by rw [← flatten_valleyRuns w, hvr]; rfl
    subst hw_nil; simp [IsValleyFixed]
  | succ n ih =>
    intro w hlen hw_nd
    have hvr_ne : valleyRuns w ≠ [] := fun h ↦ by rw [h] at hlen; simp at hlen
    set init := (valleyRuns w).dropLast
    set V := (valleyRuns w).getLast hvr_ne
    have hvr_eq : valleyRuns w = init ++ [V] := (List.dropLast_append_getLast hvr_ne).symm
    have hinit_len : init.length = n := by
      have := congrArg List.length hvr_eq
      rw [hlen, List.length_append, List.length_singleton] at this; omega
    obtain ⟨v, vs, hV_cons, hv_le⟩ := valleyRuns_head_le V (List.getLast_mem hvr_ne)
    have hV_ne : V ≠ [] := hV_cons ▸ List.cons_ne_nil v vs
    set pref := init.flatten
    have hw_split : w = pref ++ V := by
      rw [← flatten_valleyRuns w, hvr_eq, List.flatten_append, List.flatten_singleton]
    have hgn : (valleyRuns w)[n]'(by omega) = V := by
      simp only [hvr_eq]; rw [List.getElem_append_right (by omega)]; simp [hinit_len]
    have hpref_gt : ∀ x ∈ pref, v < x := valleyRuns_lt_of_append_last (hV_cons ▸ hvr_eq)
    have hvr_pref : valleyRuns pref = init := by
      have h1 : valleyRuns w = valleyRuns pref ++ [V] := by
        rw [hw_split, hV_cons, valleyRuns_append_of_gt pref vs hpref_gt, valleyRuns_single hv_le]
      exact (List.append_inj_left' (hvr_eq.symm.trans h1) rfl).symm
    have hvr_pref_len : (valleyRuns pref).length = n := by rw [hvr_pref, hinit_len]
    have hpref_nd : pref.Nodup := (List.nodup_append.mp (hw_split ▸ hw_nd)).1
    set U := V.dropLast
    set M := V.getLast hV_ne
    have hV_snoc : V = U ++ [M] := (List.dropLast_append_getLast hV_ne).symm
    have hU_nd : U.Nodup :=
      (List.nodup_append.mp (hV_snoc ▸ (List.nodup_append.mp (hw_split ▸ hw_nd)).2.1)).1
    set Spref := ((valleyRuns pref).map List.reverse).flatten
    have hSpref_perm : Spref.Perm pref := by
      simpa [Spref, flatten_valleyRuns] using perm_flatten_map_reverse (valleyRuns pref)
    have hS_eq : ((valleyRuns w).map List.reverse).flatten = Spref ++ M :: U.reverse := by
      simp only [hvr_eq, Spref, hvr_pref, List.map_append, List.map_singleton,
        List.flatten_append, List.flatten_singleton]
      rw [hV_snoc, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hS_perm : ((valleyRuns w).map List.reverse).flatten.Perm w := by
      simpa [flatten_valleyRuns] using perm_flatten_map_reverse (valleyRuns w)
    have hS_nd : ((valleyRuns w).map List.reverse).flatten.Nodup := hS_perm.nodup_iff.mpr hw_nd
    have hget_lt : ∀ (k : ℕ) (hk : k < n),
        (valleyRuns w)[k]'(by omega) = (valleyRuns pref)[k]'(by omega) := fun k hk ↦ by
      simp only [hvr_eq, hvr_pref]; exact List.getElem_append_left (by omega)
    constructor
    · intro hss
      have hS_ne : ((valleyRuns w).map List.reverse).flatten ≠ [] := by
        rw [hS_eq]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      obtain ⟨L, M', R, hsp⟩ := List.splitMax_ne_nil hS_ne
      have hss_sp := List.stackSort_eq_of_splitMax hsp
      rw [hss, hw_split, hV_snoc, ← List.append_assoc] at hss_sp
      have hM' : M' = M := by simpa using congrArg List.getLast? hss_sp.symm
      subst M'
      have hmax_all : ∀ x ∈ ((valleyRuns w).map List.reverse).flatten, x ≠ M → x < M := by
        intro x hx hxne
        rw [← List.splitMax_append_eq hsp, List.mem_append, List.mem_cons] at hx
        rcases hx with hxL | rfl | hxR
        · exact List.splitMax_left_lt hsp hxL
        · exact absurd rfl hxne
        · exact List.splitMax_right_lt_of_nodup hS_nd hsp hxR
      have hSpref_lt : ∀ x ∈ Spref, x < M := fun x hx ↦
        hmax_all x (hS_eq ▸ List.mem_append_left _ hx) fun hxeq ↦
          (List.nodup_append.mp (hS_eq ▸ hS_nd)).2.2 x hx M List.mem_cons_self hxeq
      have hUrev_lt : ∀ x ∈ U.reverse, x < M := fun x hx ↦
        hmax_all x (hS_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem M hx)) fun hxeq ↦
          (List.nodup_cons.mp (List.nodup_append.mp (hS_eq ▸ hS_nd)).2.1).1 (hxeq ▸ hx)
      have hss_split : (((valleyRuns w).map List.reverse).flatten).stackSort =
          Spref.stackSort ++ U.reverse.stackSort ++ [M] := by
        rw [hS_eq]
        exact List.stackSort_append_max_append Spref U.reverse M hSpref_lt
          (fun x hx ↦ le_of_lt (hUrev_lt x hx))
      rw [hss, hw_split, hV_snoc, ← List.append_assoc] at hss_split
      have ⟨hpref_eq, hU_eq⟩ := List.append_inj (List.append_inj_left' hss_split rfl)
        (by rw [List.length_stackSort, hSpref_perm.length_eq])
      have hih := (ih pref hvr_pref_len hpref_nd).mp hpref_eq.symm
      have hV_pw : V.Pairwise (· < ·) := by
        rw [hV_snoc, List.pairwise_append]
        exact ⟨(stackSort_reverse_eq_self_iff hU_nd).mp hU_eq.symm, List.pairwise_singleton _ _,
          fun x hx y hy ↦ by
            rw [List.mem_singleton.mp hy]; exact hUrev_lt x (List.mem_reverse.mpr hx)⟩
      refine ⟨fun r hr ↦ ?_, fun i hi x hx ↦ ?_⟩
      · rw [hvr_eq, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr_init | rfl
        · exact hih.1 r (hvr_pref.symm ▸ hr_init)
        · exact hV_pw
      · by_cases hin : i + 1 < n
        · simpa only [hget_lt (i + 1) hin] using hih.2 i (by omega) x (hget_lt i (by omega) ▸ hx)
        · have hgi1 : (valleyRuns w)[i + 1] = V := by simp only [show i + 1 = n by omega, hgn]
          have hx_pref : x ∈ pref := by
            rw [← flatten_valleyRuns pref]
            exact List.mem_flatten.mpr ⟨(valleyRuns pref)[i]'(by omega), List.getElem_mem _,
              hget_lt i (by omega) ▸ hx⟩
          simpa only [hgi1] using hSpref_lt x (hSpref_perm.mem_iff.mpr hx_pref)
    · rintro ⟨hpw_all, hadj⟩
      have hV_pw : V.Pairwise (· < ·) := hpw_all V (List.getLast_mem hvr_ne)
      rw [hV_snoc, List.pairwise_append] at hV_pw
      have hpref_lt : ∀ x ∈ pref, x < M := by
        intro x hx
        obtain ⟨r, hr_init, hx_r⟩ := List.mem_flatten.mp hx
        obtain ⟨i, hi_init, rfl⟩ := List.mem_iff_getElem.mp hr_init
        have hgi : (valleyRuns w)[i]'(by omega) = init[i]'hi_init := by
          simp only [hvr_eq]; exact List.getElem_append_left hi_init
        have h1 := hadj i (by omega) x (hgi.symm ▸ hx_r)
        by_cases hlt : i + 1 < n
        · exact lt_trans h1 (by
            simpa only [hgn] using getLast_strictMono_of_adj (valleyRuns w)
              (fun _ hr ↦ valleyRuns_ne_nil_of_mem hr) hadj hlt (by omega))
        · simpa only [show i + 1 = n by omega, hgn] using h1
      have hpref_rhs : IsValleyFixed pref :=
        ⟨fun r hr ↦ hpw_all r (hvr_eq ▸ List.mem_append_left _ (hvr_pref ▸ hr)),
         fun i hi x hx ↦ by
           simpa only [hget_lt (i + 1) (by omega)] using
             hadj i (by omega) x ((hget_lt i (by omega)).symm ▸ hx)⟩
      rw [hS_eq, List.stackSort_append_max_append Spref U.reverse M
        (fun x hx ↦ hpref_lt x (hSpref_perm.mem_iff.mp hx))
        (fun x hx ↦ le_of_lt (hV_pw.2.2 x (List.mem_reverse.mp hx) M List.mem_cons_self)),
        (ih pref hvr_pref_len hpref_nd).mpr hpref_rhs,
        (stackSort_reverse_eq_self_iff hU_nd).mpr hV_pw.1, hw_split, hV_snoc, List.append_assoc]

/-- A permutation `ω` is a fixed point of the `2\dot{1}` machine if and only if every valley run
of `ω` is strictly increasing and the last entry of each subsequent valley run exceeds every entry
of the preceding valley run. -/
theorem twoDotOneMachine_fixed_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    twoDotOneMachine ω = ω ↔
      (∀ r ∈ valleyRuns ω.toWord, r.Pairwise (· < ·)) ∧
        ∀ (i : ℕ) (hi : i + 1 < (valleyRuns ω.toWord).length),
          ∀ x ∈ (valleyRuns ω.toWord)[i],
            x < (valleyRuns ω.toWord)[i + 1].getLast
              (valleyRuns_ne_nil_of_mem (List.getElem_mem hi)) := by
  rw [← Equiv.Perm.toWord_injective.eq_iff, toWord_twoDotOneMachine, toWord_twoDotOneStackSort]
  exact stackSort_flatten_map_reverse_valleyRuns_eq_iff ω.nodup_toWord

private lemma twoDotOneMachine_fixed_iff_isValleyFixed {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    twoDotOneMachine ω = ω ↔ IsValleyFixed ω.toWord :=
  twoDotOneMachine_fixed_iff ω

end FixedPointCharacterization

/-! ### 4. OEIS A007476 and enumeration of fixed points of the `2\dot{1}` machine -/

section FixedPointEnumeration

/-- The integer sequence OEIS A007476 defined by `a(0) = 1`, `a(1) = 1`, and
`a(n + 2) = ∑ k ∈ Finset.range (n + 1), n.choose k * a(k)`. -/
def a007476 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => ∑ k : Fin (n + 1), n.choose k.val * a007476 k.val
termination_by n => n
decreasing_by omega

@[simp] theorem a007476_zero : a007476 0 = 1 := by rw [a007476]

@[simp] theorem a007476_one : a007476 1 = 1 := by rw [a007476]

@[simp] theorem a007476_add_two (n : ℕ) :
    a007476 (n + 2) = ∑ k ∈ Finset.range (n + 1), n.choose k * a007476 k := by
  conv_lhs => rw [a007476]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ n.choose k * a007476 k) (n + 1)

theorem a007476_two : a007476 2 = 1 := by simp

theorem a007476_three : a007476 3 = 2 := by simp [Finset.sum_range_succ]

theorem a007476_four : a007476 4 = 4 := by simp [Finset.sum_range_succ]

theorem a007476_five : a007476 5 = 9 := by simp [Finset.sum_range_succ]

private lemma stackSort_apply_last {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    σ.stackSort (Fin.last k) = Fin.last k := by
  have hsplit := Equiv.Perm.map_finRange_eq_take_append_drop_last σ
  set L := ((List.finRange (k + 1)).map σ).take (σ.symm (Fin.last k)).val
  set R := ((List.finRange (k + 1)).map σ).drop ((σ.symm (Fin.last k)).val + 1)
  have hw : σ.stackSort.toWord = L.stackSort ++ R.stackSort ++ [Fin.last k] := by
    simpa [Equiv.Perm.toWord_def] using Equiv.Perm.map_finRange_stackSort_eq_append σ hsplit
  have hlen : (L.stackSort ++ R.stackSort).length = k := by
    have h := congrArg List.length hw
    rw [Equiv.Perm.length_toWord, List.length_append, List.length_singleton] at h; omega
  have hget : σ.stackSort.toWord[k]'(by simp) = Fin.last k := by
    conv_lhs => simp only [hw]
    rw [List.getElem_append_right (by omega)]; simp [hlen]
  rw [Equiv.Perm.getElem_toWord] at hget; exact hget

private lemma twoDotOneMachine_fixed_apply_last {k : ℕ} {ω : Equiv.Perm (Fin (k + 1))}
    (h : twoDotOneMachine ω = ω) : ω (Fin.last k) = Fin.last k := by
  rw [← h, twoDotOneMachine_def]
  exact stackSort_apply_last (twoDotOneStackSort ω)

private lemma takeWhile_append_of_false {α : Type*} (p : α → Bool) (a rest : List α) {q : α}
    (hq : p q = false) : (a ++ q :: rest).takeWhile p = a.takeWhile p := by
  induction a with
  | nil => simp [hq]
  | cons b bs ih => cases hpb : p b <;> simp [hpb, ih]

private lemma dropWhile_append_of_false {α : Type*} (p : α → Bool) (a rest : List α) {q : α}
    (hq : p q = false) : (a ++ q :: rest).dropWhile p = a.dropWhile p ++ q :: rest := by
  induction a with
  | nil => simp [hq]
  | cons b bs ih => cases hpb : p b <;> simp [hpb, ih]

private lemma valleyRuns_append_singleton_of_lt_max {α : Type*} [LinearOrder α]
    {l : List α} (hl : l ≠ []) {M : α} (hM : ∀ x ∈ l, x < M) :
    ∃ init V, valleyRuns l = init ++ [V] ∧ valleyRuns (l ++ [M]) = init ++ [V ++ [M]] := by
  suffices ∀ n (l : List α), l.length ≤ n → l ≠ [] → (∀ x ∈ l, x < M) →
      ∃ init V, valleyRuns l = init ++ [V] ∧ valleyRuns (l ++ [M]) = init ++ [V ++ [M]] from
    this l.length l (le_refl _) hl hM
  intro n; induction n with
  | zero => intro l hn hl _; cases l with | nil => exact absurd rfl hl | cons _ _ => simp at hn
  | succ n ih =>
    intro l hn hl hM; cases l with
    | nil => exact absurd rfl hl
    | cons x xs =>
      cases hdw : xs.dropWhile (x ≤ ·) with
      | nil =>
        have hall : ∀ y ∈ xs, x ≤ y := fun y hy ↦
          of_decide_eq_true (List.dropWhile_eq_nil_iff.mp hdw y hy)
        have hall' : ∀ y ∈ xs ++ [M], x ≤ y := fun y hy ↦ by
          rcases List.mem_append.mp hy with hy' | hy'
          · exact hall y hy'
          · rw [List.mem_singleton.mp hy']; exact le_of_lt (hM x List.mem_cons_self)
        exact ⟨[], x :: xs, by simp [valleyRuns_single hall], by simp [valleyRuns_single hall']⟩
      | cons q qs =>
        have hqx : decide (x ≤ q) = false := head_dropWhile_false (fun z ↦ decide (x ≤ z)) hdw
        have hsplit : xs = xs.takeWhile (x ≤ ·) ++ q :: qs := by
          rw [← hdw, List.takeWhile_append_dropWhile]
        have htw_app : (xs ++ [M]).takeWhile (x ≤ ·) = xs.takeWhile (x ≤ ·) := by
          conv_lhs =>
            rw [hsplit, List.append_assoc, List.cons_append,
              takeWhile_append_of_false (fun z ↦ decide (x ≤ z)) _ _ hqx]
          conv_rhs => rw [hsplit, takeWhile_append_of_false (fun z ↦ decide (x ≤ z)) _ _ hqx]
        have hdw_app : (xs ++ [M]).dropWhile (x ≤ ·) = (q :: qs) ++ [M] := by
          have htw_d : (xs.takeWhile (x ≤ ·)).dropWhile (x ≤ ·) = [] :=
            List.dropWhile_eq_nil_iff.mpr fun y hy ↦
              @List.mem_takeWhile_imp _ (fun z ↦ decide (x ≤ z)) xs y hy
          conv_lhs =>
            rw [hsplit, List.append_assoc, List.cons_append,
              dropWhile_append_of_false (fun z ↦ decide (x ≤ z)) _ _ hqx, htw_d]
          simp
        have hqlen : (q :: qs).length ≤ n := by
          have hle := List.length_dropWhile_le (fun z ↦ decide (x ≤ z)) xs
          rw [hdw] at hle; simp only [List.length_cons] at hle hn ⊢; omega
        obtain ⟨init, V, h1, h2⟩ := ih (q :: qs) hqlen (List.cons_ne_nil _ _) fun y hy ↦
          hM y (List.mem_cons_of_mem x (hsplit ▸ List.mem_append_right _ hy))
        exact ⟨(x :: xs.takeWhile (x ≤ ·)) :: init, V,
          by rw [valleyRuns_cons, hdw, h1, List.cons_append],
          by rw [List.cons_append, valleyRuns_cons, htw_app, hdw_app, h2, List.cons_append]⟩

private lemma twoDotOneMachine_extendLast_of_apply_last {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))}
    (hlast : σ (Fin.last m) = Fin.last m) :
    twoDotOneMachine (extendLast σ) = extendLast (twoDotOneMachine σ) := by
  apply Equiv.Perm.toWord_injective
  rw [toWord_twoDotOneMachine, toWord_twoDotOneStackSort, toWord_extendLast,
    toWord_extendLast, toWord_twoDotOneMachine, toWord_twoDotOneStackSort]
  set l := σ.toWord.map Fin.castSucc
  have hl_ne : l ≠ [] := fun h ↦ by have := congrArg List.length h; simp [l] at this
  have hl_nd : l.Nodup := σ.nodup_toWord.map (Fin.castSucc_injective _)
  have hl_lt : ∀ x ∈ l, x < Fin.last (m + 1) := fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; exact Fin.castSucc_lt_last u
  have hl_le : ∀ x ∈ l, x ≤ (Fin.last m).castSucc := fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last u)
  have hl_last : l.getLast hl_ne = (Fin.last m).castSucc := by
    rw [List.getLast_eq_getElem]
    simp only [l, List.length_map, Equiv.Perm.length_toWord, Nat.add_sub_cancel, List.getElem_map,
      Equiv.Perm.getElem_toWord]
    exact congrArg Fin.castSucc hlast
  have hrhs_map :
      ((((valleyRuns σ.toWord).map List.reverse).flatten).stackSort).map Fin.castSucc =
        (((valleyRuns l).map List.reverse).flatten).stackSort := by
    rw [← list_stackSort_map_strictMono Fin.strictMono_castSucc,
      valleyRuns_map_strictMono Fin.strictMono_castSucc, List.map_flatten, List.map_map,
      List.map_map]
    congr 1; apply congrArg List.flatten; apply List.map_congr_left
    intro r _; simp [List.map_reverse]
  rw [hrhs_map]
  obtain ⟨init, V, h1, h2⟩ := valleyRuns_append_singleton_of_lt_max hl_ne hl_lt
  have hV_ne : V ≠ [] :=
    valleyRuns_ne_nil_of_mem (h1 ▸ List.mem_append_right _ List.mem_cons_self)
  have hl_fl : init.flatten ++ V = l := by
    simpa [List.flatten_append, List.flatten_singleton] using
      (congrArg List.flatten h1).symm.trans (flatten_valleyRuns l)
  have hV_last : V.getLast hV_ne = (Fin.last m).castSucc := by
    rw [← hl_last]; conv_rhs => simp only [← hl_fl]
    exact (List.getLast_append_of_ne_nil _ hV_ne).symm
  set U := V.dropLast
  set a := (Fin.last m).castSucc
  have hV_snoc : V = U ++ [a] := by rw [← hV_last, List.dropLast_append_getLast hV_ne]
  set Sinit := (init.map List.reverse).flatten
  have hSinit_perm : Sinit.Perm init.flatten := perm_flatten_map_reverse init
  have hSinit_lt_a : ∀ x ∈ Sinit, x < a := fun x hx ↦ by
    have hx' : x ∈ init.flatten := hSinit_perm.mem_iff.mp hx
    exact lt_of_le_of_ne (hl_le x (hl_fl ▸ List.mem_append_left _ hx')) fun heq ↦
      (List.nodup_append.mp (hl_fl ▸ hl_nd)).2.2 x hx' a
        (hV_snoc ▸ List.mem_append_right _ List.mem_cons_self) heq
  have hU_lt_a : ∀ x ∈ U.reverse, x ≤ a := fun x hx ↦
    hl_le x (hl_fl ▸ List.mem_append_right _ (hV_snoc ▸ List.mem_append_left _
      (List.mem_reverse.mp hx)))
  have hVrev_ss : V.reverse.stackSort = U.reverse.stackSort ++ [a] := by
    have hvr : V.reverse = [] ++ a :: U.reverse := by simp [hV_snoc]
    rw [hvr, List.stackSort_append_max_append [] U.reverse a (by simp) hU_lt_a,
      List.stackSort_nil, List.nil_append]
  have hlhs_w : ((valleyRuns (l ++ [Fin.last (m + 1)])).map List.reverse).flatten =
      Sinit ++ Fin.last (m + 1) :: V.reverse := by simp [h2, Sinit, List.reverse_append]
  have hrhs_w : ((valleyRuns l).map List.reverse).flatten = Sinit ++ a :: U.reverse := by
    simp [h1, hV_snoc, Sinit, List.reverse_append]
  rw [hlhs_w, hrhs_w,
    List.stackSort_append_max_append Sinit V.reverse (Fin.last (m + 1))
      (fun x hx ↦ hl_lt x (hl_fl ▸ List.mem_append_left _ (hSinit_perm.mem_iff.mp hx)))
      (fun x hx ↦ le_of_lt (hl_lt x (hl_fl ▸ List.mem_append_right _ (List.mem_reverse.mp hx)))),
    List.stackSort_append_max_append Sinit U.reverse a hSinit_lt_a hU_lt_a, hVrev_ss]
  simp only [List.append_assoc]

private lemma isValleyFixed_map_strictMono_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (w : List α) :
    IsValleyFixed (w.map f) ↔ IsValleyFixed w := by
  have hvr := valleyRuns_map_strictMono hf w
  have hpw_map : ∀ r : List α, (r.map f).Pairwise (· < ·) ↔ r.Pairwise (· < ·) := fun r ↦ by
    rw [List.pairwise_map]
    exact List.pairwise_iff_getElem.trans
      (by simp only [hf.lt_iff_lt]; exact List.pairwise_iff_getElem.symm)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun r hr ↦ (hpw_map r).mp (h1 (r.map f) (hvr ▸ List.mem_map_of_mem hr)),
      fun i hi x hx ↦ ?_⟩
    have hi' : i + 1 < (valleyRuns (w.map f)).length := by simpa [hvr] using hi
    have hgi : (valleyRuns (w.map f))[i] = ((valleyRuns w)[i]).map f := by simp [hvr]
    have hgi1 : (valleyRuns (w.map f))[i + 1] = ((valleyRuns w)[i + 1]).map f := by simp [hvr]
    have hlast : (valleyRuns (w.map f))[i + 1].getLast
        (valleyRuns_ne_nil_of_mem (List.getElem_mem hi')) =
        f ((valleyRuns w)[i + 1].getLast (valleyRuns_ne_nil_of_mem (List.getElem_mem hi))) := by
      simp [hgi1, List.getLast_map]
    exact hf.lt_iff_lt.mp (hlast ▸ h2 i hi' (f x) (hgi ▸ List.mem_map_of_mem hx))
  · rintro ⟨h1, h2⟩
    refine ⟨fun r hr ↦ ?_, fun i hi x hx ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hvr ▸ hr); exact (hpw_map u).mpr (h1 u hu)
    · have hi' : i + 1 < (valleyRuns w).length := by simpa [hvr] using hi
      have hgi : (valleyRuns (w.map f))[i] = ((valleyRuns w)[i]).map f := by simp [hvr]
      have hgi1 : (valleyRuns (w.map f))[i + 1] = ((valleyRuns w)[i + 1]).map f := by simp [hvr]
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hgi ▸ hx)
      have hlast : (valleyRuns (w.map f))[i + 1].getLast
          (valleyRuns_ne_nil_of_mem (List.getElem_mem hi)) =
          f ((valleyRuns w)[i + 1].getLast
            (valleyRuns_ne_nil_of_mem (List.getElem_mem hi'))) := by
        simp [hgi1, List.getLast_map]
      rw [hlast]; exact hf (h2 i hi' u hu)

private lemma isValleyFixed_append_zero_run {α : Type*} [LinearOrder α]
    {P M : List α} {z m : α} (hzm : z < m)
    (hP : ∀ x ∈ P, z < x ∧ x < m) (hM : ∀ x ∈ M, z < x ∧ x < m) :
    IsValleyFixed (P ++ z :: (M ++ [m])) ↔ IsValleyFixed P ∧ M.Pairwise (· < ·) := by
  have hQ_ge : ∀ y ∈ M ++ [m], z ≤ y := fun y hy ↦ by
    rcases List.mem_append.mp hy with hy' | hy'
    · exact le_of_lt (hM y hy').1
    · rw [List.mem_singleton.mp hy']; exact le_of_lt hzm
  have hvr : valleyRuns (P ++ z :: (M ++ [m])) = valleyRuns P ++ [z :: (M ++ [m])] := by
    rw [valleyRuns_append_of_gt P (M ++ [m]) (fun x hx ↦ (hP x hx).1), valleyRuns_single hQ_ge]
  have hQ_pw : (z :: (M ++ [m])).Pairwise (· < ·) ↔ M.Pairwise (· < ·) := by
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨fun h ↦ h.2.1, fun h ↦ ⟨fun y hy ↦ ?_, h, List.pairwise_singleton _ _,
      fun x hx y hy ↦ by rw [List.mem_singleton.mp hy]; exact (hM x hx).2⟩⟩
    rcases List.mem_append.mp hy with hy' | hy'
    · exact (hM y hy').1
    · rw [List.mem_singleton.mp hy']; exact hzm
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun r hr ↦ h1 r (hvr ▸ List.mem_append_left _ hr), fun i hi x hx ↦ ?_⟩,
      hQ_pw.mp (h1 _ (hvr ▸ List.mem_append_right _ List.mem_cons_self))⟩
    have hi_w : i + 1 < (valleyRuns (P ++ z :: (M ++ [m]))).length := by rw [hvr]; simp; omega
    have hgi : (valleyRuns (P ++ z :: (M ++ [m])))[i] = (valleyRuns P)[i] := by
      simp only [hvr]; exact List.getElem_append_left (by omega)
    have hgi1 : (valleyRuns (P ++ z :: (M ++ [m])))[i + 1] = (valleyRuns P)[i + 1] := by
      simp only [hvr]; exact List.getElem_append_left hi
    simpa only [hgi1] using h2 i hi_w x (hgi.symm ▸ hx)
  · rintro ⟨⟨h1, h2⟩, hM_pw⟩
    refine ⟨fun r hr ↦ ?_, fun i hi x hx ↦ ?_⟩
    · rw [hvr, List.mem_append, List.mem_singleton] at hr
      rcases hr with hrP | rfl
      · exact h1 r hrP
      · exact hQ_pw.mpr hM_pw
    · by_cases hiP : i + 1 < (valleyRuns P).length
      · have hgi : (valleyRuns (P ++ z :: (M ++ [m])))[i] = (valleyRuns P)[i] := by
          simp only [hvr]; exact List.getElem_append_left (by omega)
        have hgi1 : (valleyRuns (P ++ z :: (M ++ [m])))[i + 1] = (valleyRuns P)[i + 1] := by
          simp only [hvr]; exact List.getElem_append_left hiP
        simpa only [hgi1] using h2 i hiP x (hgi ▸ hx)
      · have hieq : i + 1 = (valleyRuns P).length := by
          rw [hvr, List.length_append, List.length_singleton] at hi; omega
        have hgi : (valleyRuns (P ++ z :: (M ++ [m])))[i] = (valleyRuns P)[i]'(by omega) := by
          simp only [hvr]; exact List.getElem_append_left (by omega)
        have hgi1 : (valleyRuns (P ++ z :: (M ++ [m])))[i + 1] = z :: (M ++ [m]) := by
          simp only [hvr]; rw [List.getElem_append_right (by omega)]; simp [hieq]
        have hxP : x ∈ P := by
          rw [← flatten_valleyRuns P]
          exact List.mem_flatten.mpr ⟨(valleyRuns P)[i]'(by omega), List.getElem_mem _, hgi ▸ hx⟩
        have hgl : (valleyRuns (P ++ z :: (M ++ [m])))[i + 1].getLast
            (valleyRuns_ne_nil_of_mem (List.getElem_mem hi)) = m := by simp [hgi1]
        rw [hgl]; exact (hP x hxP).2

private lemma fixed_next_eq_zero {n j : ℕ} (hj : j < n + 1)
    {ω : Equiv.Perm (Fin (n + 3))} (hfix : twoDotOneMachine ω = ω)
    (hpos : ω ⟨j, by omega⟩ = ⟨n + 1, by omega⟩) :
    ω ⟨j + 1, by omega⟩ = 0 := by
  have hlast : ω (Fin.last (n + 2)) = Fin.last (n + 2) := twoDotOneMachine_fixed_apply_last hfix
  set p0 := ω.symm 0
  have hp0_lt : p0.val < n + 2 := lt_of_le_of_ne (Nat.le_of_lt_succ p0.isLt) fun h ↦ by
    have := congrArg ω (Fin.ext h : p0 = Fin.last (n + 2)); simp [p0, hlast] at this
  have hsplit : ω.toWord = ω.toWord.take p0.val ++ 0 :: ω.toWord.drop (p0.val + 1) := by
    have h1 := (List.take_append_drop p0.val ω.toWord).symm
    have hgeti : ω.toWord[p0.val]'(by simp) = 0 := by rw [Equiv.Perm.getElem_toWord]; simp [p0]
    rw [List.drop_eq_getElem_cons (by simp), hgeti] at h1; exact h1
  set L := ω.toWord.take p0.val
  set R := ω.toWord.drop (p0.val + 1)
  have hL_len : L.length = p0.val := by simp [L]
  have hnodup : (L ++ 0 :: R).Nodup := hsplit ▸ ω.nodup_toWord
  have hvr : valleyRuns ω.toWord = valleyRuns L ++ [0 :: R] := by
    rw [hsplit, valleyRuns_append_of_gt L R fun x hx ↦
      lt_of_le_of_ne (Fin.zero_le x) fun heq ↦
        (List.nodup_append.mp hnodup).2.2 x hx 0 List.mem_cons_self heq.symm,
      valleyRuns_single (fun x _ ↦ Fin.zero_le x)]
  have hchar := (twoDotOneMachine_fixed_iff ω).mp hfix
  rcases lt_trichotomy p0.val (j + 1) with hlt | heq | hgt
  · exfalso
    have hp0_ne_j : p0.val ≠ j := fun h ↦ by
      have h0 : ω ⟨j, by omega⟩ = 0 := by
        simpa [p0] using congrArg ω (Fin.ext h.symm : (⟨j, by omega⟩ : Fin (n + 3)) = p0)
      rw [hpos] at h0; have := congrArg Fin.val h0; simp at this
    have hlt' : p0.val < j := by omega
    have hR_pw : R.Pairwise (· < ·) :=
      (List.pairwise_cons.mp (hchar.1 _ (hvr ▸ List.mem_append_right _ List.mem_cons_self))).2
    have hR_len : R.length = n + 3 - (p0.val + 1) := by simp [R]
    let idx : Fin (n + 3) := ⟨j + 1, by omega⟩
    have h1 : R[j - (p0.val + 1)]'(by omega) = ⟨n + 1, by omega⟩ := by
      simp only [R, List.getElem_drop, Equiv.Perm.getElem_toWord]
      convert hpos using 2; ext; dsimp; omega
    have h2 : R[j + 1 - (p0.val + 1)]'(by omega) = ω idx := by
      simp only [R, List.getElem_drop, Equiv.Perm.getElem_toWord]
      congr 1; ext; dsimp [idx]; omega
    have h3 : R[n + 2 - (p0.val + 1)]'(by omega) = Fin.last (n + 2) := by
      simp only [R, List.getElem_drop, Equiv.Perm.getElem_toWord]
      convert hlast using 2; ext; dsimp; omega
    have hlt12 : (⟨n + 1, by omega⟩ : Fin (n + 3)) < ω idx :=
      h1 ▸ h2 ▸ List.pairwise_iff_getElem.mp hR_pw _ _ (by omega) (by omega) (by omega)
    have hlt23 : ω idx < Fin.last (n + 2) :=
      h2 ▸ h3 ▸ List.pairwise_iff_getElem.mp hR_pw _ _ (by omega) (by omega) (by omega)
    have hv1 : n + 1 < (ω idx).val := hlt12
    have hv2 : (ω idx).val < n + 2 := hlt23
    omega
  · simpa [p0] using congrArg ω (Fin.ext heq.symm : (⟨j + 1, by omega⟩ : Fin (n + 3)) = p0)
  · exfalso
    have hL_nd : L.Nodup := (List.nodup_append.mp hnodup).1
    have hL_j : L[j]'(by omega) = ⟨n + 1, by omega⟩ := by
      simp only [L, List.getElem_take, Equiv.Perm.getElem_toWord]; exact hpos
    have hL_le : ∀ x ∈ L, x ≤ ⟨n + 1, by omega⟩ := fun x hx ↦ by
      have hx_ne_last : x ≠ Fin.last (n + 2) := fun heq ↦ by
        obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hx
        simp only [L, List.getElem_take, Equiv.Perm.getElem_toWord] at hgetk
        have := congrArg Fin.val (ω.injective (hgetk.trans (heq.trans hlast.symm)))
        simp at this; omega
      have hne_val : x.val ≠ n + 2 := fun h ↦ hx_ne_last (Fin.ext h)
      change x.val ≤ n + 1; omega
    have hn1_mem : (⟨n + 1, by omega⟩ : Fin (n + 3)) ∈ (valleyRuns L).flatten := by
      rw [flatten_valleyRuns]; exact hL_j ▸ List.getElem_mem (by omega)
    obtain ⟨r, hr_mem, hn1_r⟩ := List.mem_flatten.mp hn1_mem
    obtain ⟨i, hi_len, rfl⟩ := List.mem_iff_getElem.mp hr_mem
    by_cases hi1 : i + 1 < (valleyRuns L).length
    · have hi_w : i + 1 < (valleyRuns ω.toWord).length := by rw [hvr]; simp; omega
      have hgi : (valleyRuns ω.toWord)[i] = (valleyRuns L)[i] := by
        simp only [hvr]; exact List.getElem_append_left (by omega)
      have hgi1 : (valleyRuns ω.toWord)[i + 1] = (valleyRuns L)[i + 1] := by
        simp only [hvr]; exact List.getElem_append_left hi1
      have hlt := hchar.2 i hi_w ⟨n + 1, by omega⟩ (hgi.symm ▸ hn1_r)
      set y := (valleyRuns L)[i + 1].getLast (valleyRuns_ne_nil_of_mem (List.getElem_mem hi1))
      have hgl_in_L : y ∈ L := by
        rw [← flatten_valleyRuns L]
        exact List.mem_flatten.mpr ⟨(valleyRuns L)[i + 1], List.getElem_mem hi1, List.getLast_mem _⟩
      exact not_le_of_gt (by simpa only [hgi1] using hlt) (hL_le y hgl_in_L)
    · have hi_last : i = (valleyRuns L).length - 1 := by omega
      have hvrL_ne : valleyRuns L ≠ [] := fun h ↦ by rw [h] at hi_len; simp at hi_len
      have hV_eq : (valleyRuns L)[i]'hi_len = (valleyRuns L).getLast hvrL_ne := by
        rw [List.getLast_eq_getElem]; congr 1
      have hV_ne : (valleyRuns L).getLast hvrL_ne ≠ [] :=
        valleyRuns_ne_nil_of_mem (List.getLast_mem hvrL_ne)
      have hV_pw : ((valleyRuns L).getLast hvrL_ne).Pairwise (· < ·) :=
        hchar.1 _ (hvr ▸ List.mem_append_left _ (List.getLast_mem hvrL_ne))
      have hV_last : ((valleyRuns L).getLast hvrL_ne).getLast hV_ne = ⟨n + 1, by omega⟩ := by
        set V := (valleyRuns L).getLast hvrL_ne
        have hsnoc : V = V.dropLast ++ [V.getLast hV_ne] :=
          (List.dropLast_append_getLast hV_ne).symm
        have hmem : (⟨n + 1, by omega⟩ : Fin (n + 3)) ∈ V := hV_eq ▸ hn1_r
        rw [hsnoc, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hdl | heq
        · exfalso
          rw [hsnoc, List.pairwise_append] at hV_pw
          have hlt := hV_pw.2.2 _ hdl _ List.mem_cons_self
          have hgl_L : V.getLast hV_ne ∈ L :=
            flatten_valleyRuns L ▸
              List.mem_flatten.mpr ⟨V, List.getLast_mem hvrL_ne, List.getLast_mem hV_ne⟩
          exact not_le_of_gt hlt (hL_le _ hgl_L)
        · exact heq.symm
      have hL_ne : L ≠ [] := fun h ↦ by rw [h] at hL_len; simp at hL_len; omega
      have hL_last : L.getLast hL_ne = ⟨n + 1, by omega⟩ := by
        have hfl : (valleyRuns L).dropLast.flatten ++ (valleyRuns L).getLast hvrL_ne = L := by
          simpa [List.flatten_append, List.flatten_singleton] using
            (congrArg List.flatten (List.dropLast_append_getLast hvrL_ne)).trans
              (flatten_valleyRuns L)
        have hgl := List.getLast_append_of_ne_nil
          (l := (valleyRuns L).dropLast.flatten) (h₂ := hV_ne)
          (List.append_ne_nil_of_right_ne_nil _ hV_ne)
        rw [hV_last] at hgl
        simpa only [hfl] using hgl
      have hL_end : L[p0.val - 1]'(by omega) = ⟨n + 1, by omega⟩ := by
        rw [← hL_last, List.getLast_eq_getElem]; congr 1; omega
      have hj_eq := (List.Nodup.getElem_inj_iff hL_nd).mp (hL_j.trans hL_end.symm)
      omega

private lemma eq_of_perm_of_pairwise_lt {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd hp.symm.nil_eq (List.cons_ne_nil _ _).symm
    | cons b t₂ =>
      obtain rfl : a = b := by
        rcases List.mem_cons.mp (hp.mem_iff.mp List.mem_cons_self) with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp (hp.symm.mem_iff.mp List.mem_cons_self) with rfl | hb'
          · rfl
          · exact absurd ((List.pairwise_cons.mp h2).1 a ha')
              (lt_asymm ((List.pairwise_cons.mp h1).1 b hb'))
      congr 1
      exact ih ((List.perm_cons a).mp hp)
        (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2

private lemma perm_finRange_of_nodup_length {k : ℕ} {w : List (Fin k)}
    (hnd : w.Nodup) (hlen : w.length = k) : w.Perm (List.finRange k) := by
  rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange k)]
  have htf : w.toFinset = Finset.univ := Finset.eq_univ_of_card _
    (by rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin])
  intro a; simp only [List.mem_finRange, iff_true]
  exact List.mem_toFinset.mp (htf ▸ Finset.mem_univ a)

private lemma pairwise_lt_sort {α : Type*} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((Finset.pairwise_sort s (· ≤ ·)).and (Finset.sort_nodup s (· ≤ ·))).imp
    fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

private def embMid (n : ℕ) : Fin n ↪ Fin (n + 3) :=
  ⟨fun t ↦ ⟨t.val + 1, by omega⟩,
   fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private lemma embMid_val (n : ℕ) (t : Fin n) : (embMid n t).val = t.val + 1 := rfl

private lemma embMid_bounds (n : ℕ) (t : Fin n) :
    (0 : Fin (n + 3)) < embMid n t ∧ embMid n t < Fin.last (n + 2) :=
  ⟨Fin.lt_def.mpr (by rw [Fin.val_zero, embMid_val]; omega),
   Fin.lt_def.mpr (by dsimp; rw [embMid_val]; omega)⟩

private lemma notMem_map_embMid {n : ℕ} (S : Finset (Fin n)) :
    (⟨n + 1, by omega⟩ : Fin (n + 3)) ∉ S.map (embMid n) := by
  rw [Finset.mem_map]; rintro ⟨t, _, ht⟩
  have := congrArg Fin.val ht; rw [embMid_val] at this; dsimp at this; omega

private lemma card_insert_map_embMid {n j : ℕ} (S : Finset (Fin n)) (hS : S.card = j) :
    (insert (⟨n + 1, by omega⟩ : Fin (n + 3)) (S.map (embMid n))).card = j + 1 := by
  rw [Finset.card_insert_of_notMem (notMem_map_embMid S), Finset.card_map, hS]

private lemma mem_map_orderEmb_bounds {n j : ℕ} (S : Finset (Fin n)) (hS : S.card = j)
    (l : List (Fin (j + 1))) :
    let f := (insert (⟨n + 1, by omega⟩ : Fin (n + 3)) (S.map (embMid n))).orderEmbOfFin
      (card_insert_map_embMid S hS)
    ∀ x ∈ l.map f, (0 : Fin (n + 3)) < x ∧ x < Fin.last (n + 2) := by
  intro f x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  rcases Finset.mem_insert.mp (Finset.orderEmbOfFin_mem
      (insert _ (S.map (embMid n))) (card_insert_map_embMid S hS) a) with h | h
  · rw [h]; exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
  · obtain ⟨t, _, ht⟩ := Finset.mem_map.mp h; rw [← ht]; exact embMid_bounds n t

private lemma mem_sort_embMid_bounds {n : ℕ} (S : Finset (Fin n)) :
    ∀ x ∈ (S.map (embMid n)).sort (· ≤ ·), (0 : Fin (n + 3)) < x ∧ x < Fin.last (n + 2) := by
  intro x hx
  obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp ((Finset.mem_sort (· ≤ ·)).mp hx)
  exact embMid_bounds n t

private lemma orderEmb_insert_last {n j : ℕ} (S : Finset (Fin n)) (hS : S.card = j) :
    (insert (⟨n + 1, by omega⟩ : Fin (n + 3)) (S.map (embMid n))).orderEmbOfFin
        (card_insert_map_embMid S hS) (Fin.last j) =
      ⟨n + 1, by omega⟩ := by
  set S' := insert (⟨n + 1, by omega⟩ : Fin (n + 3)) (S.map (embMid n))
  set f := S'.orderEmbOfFin (card_insert_map_embMid S hS)
  obtain ⟨a, ha⟩ : (⟨n + 1, by omega⟩ : Fin (n + 3)) ∈ Set.range f := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self _ _
  have hle2 : f (Fin.last j) ≤ ⟨n + 1, by omega⟩ := by
    rcases Finset.mem_insert.mp (Finset.orderEmbOfFin_mem S' _ (Fin.last j)) with h | h
    · exact le_of_eq h
    · obtain ⟨t, _, ht⟩ := Finset.mem_map.mp h
      change (f (Fin.last j)).val ≤ n + 1; rw [← ht, embMid_val]; omega
  exact le_antisymm hle2 (ha ▸ f.monotone (Fin.le_last a))

private def mkFiberWord {n j : ℕ} (S : Finset (Fin n)) (hS : S.card = j)
    (τ : Equiv.Perm (Fin (j + 1))) : List (Fin (n + 3)) :=
  let f := (insert (⟨n + 1, by omega⟩ : Fin (n + 3)) (S.map (embMid n))).orderEmbOfFin
    (card_insert_map_embMid S hS)
  τ.toWord.map f ++
    0 :: (((Finset.univ \ S).map (embMid n)).sort (· ≤ ·) ++ [Fin.last (n + 2)])

private lemma mkFiberWord_perm {n j : ℕ} (hj : j < n + 1) (S : Finset (Fin n)) (hS : S.card = j)
    (τ : Equiv.Perm (Fin (j + 1))) :
    (mkFiberWord S hS τ).Perm (List.finRange (n + 3)) := by
  set S' := insert (⟨n + 1, by omega⟩ : Fin (n + 3)) (S.map (embMid n))
  set f := S'.orderEmbOfFin (card_insert_map_embMid S hS)
  set P := τ.toWord.map f
  set T := (Finset.univ \ S).map (embMid n)
  set M := T.sort (· ≤ ·)
  have hP_lt := mem_map_orderEmb_bounds S hS τ.toWord
  have hM_lt := mem_sort_embMid_bounds (Finset.univ \ S)
  have hPM_disj : List.Disjoint P M := fun x hxP hxM ↦ by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hxP
    obtain ⟨t, ht, htx⟩ := Finset.mem_map.mp ((Finset.mem_sort (· ≤ ·)).mp hxM)
    rcases Finset.mem_insert.mp (Finset.orderEmbOfFin_mem S' _ a) with h | h
    · have := congrArg Fin.val (htx.trans h); rw [embMid_val] at this; dsimp at this; omega
    · obtain ⟨s, hs, hsx⟩ := Finset.mem_map.mp h
      exact (Finset.mem_sdiff.mp ht).2 ((embMid n).injective (hsx.trans htx.symm) ▸ hs)
  have hnd : (P ++ 0 :: (M ++ [Fin.last (n + 2)])).Nodup := by
    rw [List.nodup_append, List.nodup_cons, List.nodup_append]
    refine ⟨τ.nodup_toWord.map f.injective,
      ⟨?_, Finset.sort_nodup T (· ≤ ·), List.nodup_singleton _, ?_⟩, ?_⟩
    · intro h0
      rcases List.mem_append.mp h0 with h0M | h0L
      · exact lt_irrefl 0 (hM_lt 0 h0M).1
      · have := congrArg Fin.val (List.mem_singleton.mp h0L); simp at this
    · intro x hxM y hyL heq; rw [heq, List.mem_singleton.mp hyL] at hxM
      exact lt_irrefl _ (hM_lt _ hxM).2
    · intro x hxP y hy heq; subst heq
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact lt_irrefl 0 (hP_lt 0 hxP).1
      · rcases List.mem_append.mp hy' with hxM | hxL
        · exact hPM_disj hxP hxM
        · rw [List.mem_singleton.mp hxL] at hxP; exact lt_irrefl _ (hP_lt _ hxP).2
  have hT_card : T.card = n - j := by
    rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin, hS]
  have hlen : (P ++ 0 :: (M ++ [Fin.last (n + 2)])).length = n + 3 := by
    simp only [P, M, List.length_append, List.length_map, Equiv.Perm.length_toWord,
      List.length_cons, List.length_nil, Finset.length_sort, hT_card]
    omega
  exact perm_finRange_of_nodup_length hnd hlen

private lemma card_fixed_fiber_lt {n j : ℕ} (hj : j < n + 1) :
    ((Finset.univ.filter (fun ω : Equiv.Perm (Fin (n + 3)) ↦ twoDotOneMachine ω = ω)).filter
      (fun ω ↦ (ω.symm ⟨n + 1, by omega⟩).val = j)).card =
      n.choose j * (Finset.univ.filter
        (fun τ : Equiv.Perm (Fin (j + 1)) ↦ twoDotOneMachine τ = τ)).card := by
  set fixedN := Finset.univ.filter (fun ω : Equiv.Perm (Fin (n + 3)) ↦ twoDotOneMachine ω = ω)
  set fixedJ := Finset.univ.filter (fun τ : Equiv.Perm (Fin (j + 1)) ↦ twoDotOneMachine τ = τ)
  set dom := (Finset.powersetCard j (Finset.univ : Finset (Fin n))) ×ˢ fixedJ
  have hdom_card : dom.card = n.choose j * fixedJ.card := by
    simp [dom, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hdom_card]
  let fS : ∀ (S : Finset (Fin n)) (_ : S.card = j), Fin (j + 1) ↪o Fin (n + 3) :=
    fun S hS ↦ (insert (⟨n + 1, by omega⟩ : Fin (n + 3))
      (S.map (embMid n))).orderEmbOfFin (card_insert_map_embMid S hS)
  let fwd : (p : Finset (Fin n) × Equiv.Perm (Fin (j + 1))) → p ∈ dom →
      Equiv.Perm (Fin (n + 3)) := fun p hp ↦
    Equiv.Perm.ofWord
      (mkFiberWord p.1 (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2 p.2)
      (mkFiberWord_perm hj p.1 (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2 p.2)
  refine (Finset.card_bij fwd ?_ ?_ ?_).symm
  · intro ⟨S, τ⟩ hp
    have hS : S.card = j := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
    have hτ : twoDotOneMachine τ = τ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    set ω := fwd (S, τ) hp
    have hω_word : ω.toWord = mkFiberWord S hS τ := Equiv.Perm.toWord_ofWord _ _
    have hω_fix : twoDotOneMachine ω = ω := by
      rw [twoDotOneMachine_fixed_iff_isValleyFixed, hω_word, mkFiberWord,
        isValleyFixed_append_zero_run (Fin.lt_def.mpr (by dsimp; omega))
          (mem_map_orderEmb_bounds S hS τ.toWord) (mem_sort_embMid_bounds (Finset.univ \ S)),
        isValleyFixed_map_strictMono_iff (fS S hS).strictMono]
      exact ⟨(twoDotOneMachine_fixed_iff_isValleyFixed τ).mp hτ, pairwise_lt_sort _⟩
    have hω_j : ω ⟨j, by omega⟩ = ⟨n + 1, by omega⟩ := by
      have hget : ω.toWord[j]'(by simp; omega) = ⟨n + 1, by omega⟩ := by
        simp only [hω_word, mkFiberWord]; rw [List.getElem_append_left (by simp)]
        simp only [List.getElem_map, Equiv.Perm.getElem_toWord]
        have hlast_τ : τ ⟨j, Nat.lt_succ_self j⟩ = Fin.last j :=
          twoDotOneMachine_fixed_apply_last hτ
        rw [hlast_τ]; exact orderEmb_insert_last S hS
      rw [Equiv.Perm.getElem_toWord] at hget; exact hget
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, hω_fix⟩, ?_⟩
    have hsymm : ω.symm ⟨n + 1, by omega⟩ = ⟨j, by omega⟩ := ω.injective (by simp [hω_j])
    simp [hsymm]
  · intro ⟨S₁, τ₁⟩ hp₁ ⟨S₂, τ₂⟩ hp₂ heq
    have hS₁ : S₁.card = j := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).2
    have hS₂ : S₂.card = j := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).1).2
    have hword : mkFiberWord S₁ hS₁ τ₁ = mkFiberWord S₂ hS₂ τ₂ := by
      simpa only [fwd, Equiv.Perm.toWord_ofWord] using congrArg Equiv.Perm.toWord heq
    have hP_eq : τ₁.toWord.map (fS S₁ hS₁) = τ₂.toWord.map (fS S₂ hS₂) := by
      have htk := congrArg (List.take (j + 1)) hword
      simpa only [mkFiberWord, fS,
        List.take_left' (by simp : (τ₁.toWord.map (fS S₁ hS₁)).length = j + 1),
        List.take_left' (by simp : (τ₂.toWord.map (fS S₂ hS₂)).length = j + 1)] using htk
    have hmem_P : ∀ (S : Finset (Fin n)) (hS : S.card = j) (τ : Equiv.Perm (Fin (j + 1)))
        (t : Fin n), embMid n t ∈ τ.toWord.map (fS S hS) ↔ t ∈ S := by
      intro S hS τ t; constructor
      · intro hx
        obtain ⟨a, _, ha⟩ := List.mem_map.mp hx
        rcases Finset.mem_insert.mp (ha ▸ Finset.orderEmbOfFin_mem
            (insert _ (S.map (embMid n))) (card_insert_map_embMid S hS) a) with h | h
        · have := congrArg Fin.val h; rw [embMid_val] at this; dsimp at this; omega
        · obtain ⟨s, hs, hst⟩ := Finset.mem_map.mp h; exact (embMid n).injective hst ▸ hs
      · intro ht
        obtain ⟨a, ha⟩ : embMid n t ∈ Set.range (fS S hS) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨t, ht, rfl⟩)
        exact List.mem_map.mpr ⟨a, Equiv.Perm.mem_toWord τ a, ha⟩
    have hS_eq : S₁ = S₂ := by
      ext t; rw [← hmem_P S₁ hS₁ τ₁ t, hP_eq, hmem_P S₂ hS₂ τ₂ t]
    subst hS_eq
    exact Prod.ext rfl (Equiv.Perm.toWord_injective
      ((List.map_injective_iff.mpr (fS S₁ hS₁).injective) hP_eq))
  · intro ω hω
    rw [Finset.mem_filter, Finset.mem_filter] at hω
    rcases hω with ⟨⟨_, hfix⟩, hpos_val⟩
    have hlast : ω (Fin.last (n + 2)) = Fin.last (n + 2) := twoDotOneMachine_fixed_apply_last hfix
    have hpos : ω ⟨j, by omega⟩ = ⟨n + 1, by omega⟩ := by
      simpa using congrArg ω (Fin.ext hpos_val.symm : (⟨j, by omega⟩ : Fin (n + 3)) =
        ω.symm ⟨n + 1, by omega⟩)
    have hzero : ω ⟨j + 1, by omega⟩ = 0 := fixed_next_eq_zero hj hfix hpos
    set P := ω.toWord.take (j + 1)
    set M := (ω.toWord.drop (j + 2)).dropLast
    have hP_len : P.length = j + 1 := by simp [P]; omega
    have hdrop_ne : ω.toWord.drop (j + 2) ≠ [] := fun h ↦ by
      have := congrArg List.length h; simp at this; omega
    have hdrop_last : (ω.toWord.drop (j + 2)).getLast hdrop_ne = Fin.last (n + 2) := by
      rw [List.getLast_eq_getElem]
      simp only [List.getElem_drop, List.length_drop, Equiv.Perm.length_toWord,
        Equiv.Perm.getElem_toWord]
      convert hlast using 2; ext; dsimp; omega
    have hω_split : ω.toWord = P ++ 0 :: (M ++ [Fin.last (n + 2)]) := by
      have h1 := (List.take_append_drop (j + 1) ω.toWord).symm
      have hget0 : ω.toWord[j + 1]'(by simp; omega) = 0 := by
        rw [Equiv.Perm.getElem_toWord]; exact hzero
      rw [List.drop_eq_getElem_cons (by simp; omega), hget0] at h1
      have h2 := (List.dropLast_append_getLast hdrop_ne).symm; rw [hdrop_last] at h2
      rw [h1]; congr 2
    have hnd_all := hω_split ▸ ω.nodup_toWord
    have hP_nd : P.Nodup := (List.nodup_append.mp hnd_all).1
    have hP_b : ∀ x ∈ P, (0 : Fin (n + 3)) < x ∧ x < Fin.last (n + 2) := fun x hx ↦ by
      have hdisj := (List.nodup_append.mp hnd_all).2.2 x hx
      exact ⟨lt_of_le_of_ne (Fin.zero_le x) fun h ↦ hdisj 0 List.mem_cons_self h.symm,
        lt_of_le_of_ne (Fin.le_last x) fun h ↦ hdisj _
          (List.mem_cons_of_mem 0 (List.mem_append_right _ List.mem_cons_self)) h⟩
    have hM_b : ∀ x ∈ M, (0 : Fin (n + 3)) < x ∧ x < Fin.last (n + 2) := fun x hx ↦ by
      have hrest := (List.nodup_append.mp hnd_all).2.1
      exact ⟨lt_of_le_of_ne (Fin.zero_le x) fun h ↦
          (List.nodup_cons.mp hrest).1 (List.mem_append_left _ (h ▸ hx)),
        lt_of_le_of_ne (Fin.le_last x) fun h ↦
          (List.nodup_append.mp (List.nodup_cons.mp hrest).2).2.2 x hx _ List.mem_cons_self h⟩
    have hn1_in_P : (⟨n + 1, by omega⟩ : Fin (n + 3)) ∈ P := by
      have hget : P[j]'(by omega) = ⟨n + 1, by omega⟩ := by
        simp only [P, List.getElem_take, Equiv.Perm.getElem_toWord]; exact hpos
      exact hget ▸ List.getElem_mem (by omega)
    let S : Finset (Fin n) := Finset.univ.filter (fun t ↦ embMid n t ∈ P)
    have hP_tf : P.toFinset = insert (⟨n + 1, by omega⟩ : Fin (n + 3)) (S.map (embMid n)) := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, S]
      constructor
      · intro hx
        have hxv0 : 0 < x.val := (hP_b x hx).1
        have hxvl : x.val < n + 2 := (hP_b x hx).2
        by_cases hxn1 : x.val = n + 1
        · exact Or.inl (Fin.ext hxn1)
        · have hfin : embMid n ⟨x.val - 1, by omega⟩ = x := by
            apply Fin.ext; rw [embMid_val]; dsimp; omega
          exact Or.inr ⟨⟨x.val - 1, by omega⟩, hfin.symm ▸ hx, hfin⟩
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact hn1_in_P
        · exact ht
    have hS_card : S.card = j := by
      have hc := congrArg Finset.card hP_tf
      rw [List.toFinset_card_of_nodup hP_nd, hP_len,
        Finset.card_insert_of_notMem (notMem_map_embMid S), Finset.card_map] at hc
      omega
    let e := (insert (⟨n + 1, by omega⟩ : Fin (n + 3)) (S.map (embMid n))).orderIsoOfFin
      (card_insert_map_embMid S hS_card)
    let wτ : List (Fin (j + 1)) :=
      P.attach.map fun ⟨x, hx⟩ ↦ e.symm ⟨x, hP_tf ▸ List.mem_toFinset.mpr hx⟩
    have hwτ_map : wτ.map (fS S hS_card) = P := by
      simp only [wτ, List.map_map]
      have hstep : (⇑(fS S hS_card) ∘ fun a : {x // x ∈ P} ↦ e.symm
          ⟨a.val, hP_tf ▸ List.mem_toFinset.mpr a.property⟩) = Subtype.val := by
        funext ⟨x, hx⟩; change (e (e.symm ⟨x, _⟩)).val = x; simp
      rw [hstep]
      simpa only [id_eq, List.map_id] using List.attach_map_val (l := P) (f := id)
    let τ : Equiv.Perm (Fin (j + 1)) := Equiv.Perm.ofWord wτ
      (perm_finRange_of_nodup_length (List.Nodup.of_map (fS S hS_card) (hwτ_map ▸ hP_nd))
        (by simp [wτ, hP_len]))
    have hτ_map : τ.toWord.map (fS S hS_card) = P := by rw [Equiv.Perm.toWord_ofWord, hwτ_map]
    have hsplit_fix := (isValleyFixed_append_zero_run (Fin.lt_def.mpr (by dsimp; omega)) hP_b
      hM_b).mp (hω_split ▸ (twoDotOneMachine_fixed_iff_isValleyFixed ω).mp hfix)
    have hτ_fix : twoDotOneMachine τ = τ := by
      rw [twoDotOneMachine_fixed_iff_isValleyFixed,
        ← isValleyFixed_map_strictMono_iff (fS S hS_card).strictMono, hτ_map]
      exact hsplit_fix.1
    refine ⟨(S, τ), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      hS_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_fix⟩⟩,
      Equiv.Perm.toWord_injective ?_⟩
    simp only [fwd, Equiv.Perm.toWord_ofWord, mkFiberWord]
    change τ.toWord.map (fS S hS_card) ++ _ = _
    rw [hτ_map, hω_split]; congr 2
    set T := (Finset.univ \ S).map (embMid n)
    have hM_nd : M.Nodup :=
      (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_append.mp hnd_all).2.1).2).1
    have hM_perm : (T.sort (· ≤ ·)).Perm M := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup T (· ≤ ·)) hM_nd]
      intro x; rw [Finset.mem_sort]
      have hmem_all := hω_split ▸ Equiv.Perm.mem_toWord ω x
      constructor
      · intro hxT
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hxT
        have hnotP : embMid n t ∉ P := fun h ↦
          (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem_all
        rcases hmem_all with hP | h0 | hM | hL
        · exact absurd hP hnotP
        · have := congrArg Fin.val h0; rw [embMid_val] at this; simp at this
        · exact hM
        · have := congrArg Fin.val hL; rw [embMid_val] at this; simp at this; omega
      · intro hxM
        have hnotP : x ∉ P := fun hxP ↦
          (List.nodup_append.mp hnd_all).2.2 x hxP x
            (List.mem_cons_of_mem 0 (List.mem_append_left _ hxM)) rfl
        have hxv0 : 0 < x.val := (hM_b x hxM).1
        have hxvl : x.val < n + 2 := (hM_b x hxM).2
        have hxne : x ≠ ⟨n + 1, by omega⟩ := fun h ↦ hnotP (h ▸ hn1_in_P)
        have hxn1 : x.val ≠ n + 1 := fun h ↦ hxne (Fin.ext h)
        have hfin : embMid n ⟨x.val - 1, by omega⟩ = x := by
          apply Fin.ext; rw [embMid_val]; dsimp; omega
        exact Finset.mem_map.mpr ⟨⟨x.val - 1, by omega⟩, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun hmemS ↦ hnotP (hfin ▸ (Finset.mem_filter.mp hmemS).2)⟩, hfin⟩
    exact congrArg (fun l ↦ l ++ [Fin.last (n + 2)])
      (eq_of_perm_of_pairwise_lt hM_perm (pairwise_lt_sort T) hsplit_fix.2)

private lemma card_fixed_two :
    (Finset.univ.filter (fun ω : Equiv.Perm (Fin 2) ↦ twoDotOneMachine ω = ω)).card = 1 := by
  set S := Finset.univ.filter (fun ω : Equiv.Perm (Fin 2) ↦ twoDotOneMachine ω = ω)
  have h1_mem : (1 : Equiv.Perm (Fin 2)) ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (twoDotOneMachine_fixed_iff_isValleyFixed _).mpr ?_⟩
    have hw : (1 : Equiv.Perm (Fin 2)).toWord = [(0 : Fin 2), 1] := by
      rw [Equiv.Perm.toWord_def]; decide
    rw [hw]; simp only [IsValleyFixed, valleyRuns_single (fun y _ ↦ Fin.zero_le y)]; simp
  have hrev_not : (Fin.revPerm : Equiv.Perm (Fin 2)) ∉ S := fun h ↦ by
    have hlast := twoDotOneMachine_fixed_apply_last (Finset.mem_filter.mp h).2
    simp [Fin.revPerm_apply] at hlast
  have hge : 1 ≤ S.card := Finset.one_le_card.mpr ⟨1, h1_mem⟩
  have hlt : S.card < (Finset.univ : Finset (Equiv.Perm (Fin 2))).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦
      hrev_not (h ▸ Finset.mem_univ _)⟩)
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))).card = 2 := by
    simp [Finset.card_univ, Fintype.card_perm]
  omega

/-- The fixed points of the `2\dot{1}` machine in `Equiv.Perm (Fin n)` are enumerated by OEIS
A007476. -/
theorem card_twoDotOneMachine_fixed (n : ℕ) :
    (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ twoDotOneMachine ω = ω)).card =
      a007476 n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      have hset : Finset.univ.filter
          (fun ω : Equiv.Perm (Fin 0) ↦ twoDotOneMachine ω = ω) = Finset.univ := by
        ext ω; simp [Subsingleton.elim (twoDotOneMachine ω) ω]
      rw [hset]; simp
    | 1 =>
      have hset : Finset.univ.filter
          (fun ω : Equiv.Perm (Fin 1) ↦ twoDotOneMachine ω = ω) = Finset.univ := by
        ext ω; simp [Subsingleton.elim (twoDotOneMachine ω) ω]
      rw [hset]; simp
    | 2 => rw [card_fixed_two, a007476_two]
    | n + 3 =>
      set fixedN := Finset.univ.filter (fun ω : Equiv.Perm (Fin (n + 3)) ↦ twoDotOneMachine ω = ω)
      have hmaps : Set.MapsTo (fun ω : Equiv.Perm (Fin (n + 3)) ↦ (ω.symm ⟨n + 1, by omega⟩).val)
          (fixedN : Set (Equiv.Perm (Fin (n + 3)))) (Finset.range (n + 2) : Set ℕ) := by
        intro ω hω
        rw [Finset.mem_coe, Finset.mem_filter] at hω
        rw [Finset.mem_coe, Finset.mem_range]; dsimp only
        have hlast := twoDotOneMachine_fixed_apply_last hω.2
        have hne : ω.symm ⟨n + 1, by omega⟩ ≠ Fin.last (n + 2) := fun heq ↦ by
          have h1 := congrArg ω heq
          rw [Equiv.apply_symm_apply, hlast] at h1
          have := congrArg Fin.val h1; simp at this
        have hval_ne : (ω.symm ⟨n + 1, by omega⟩).val ≠ n + 2 := fun h ↦ hne (Fin.ext h)
        have hlt := (ω.symm ⟨n + 1, by omega⟩).isLt
        omega
      rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_range_succ]
      have hcast : (Fin.last (n + 1)).castSucc = (⟨n + 1, by omega⟩ : Fin (n + 3)) := Fin.ext rfl
      have htop : (fixedN.filter (fun ω ↦ (ω.symm ⟨n + 1, by omega⟩).val = n + 1)).card =
          (Finset.univ.filter
            (fun σ : Equiv.Perm (Fin (n + 2)) ↦ twoDotOneMachine σ = σ)).card := by
        refine (Finset.card_bij (fun σ _ ↦ extendLast σ) ?_ ?_ ?_).symm
        · intro σ hσ
          rw [Finset.mem_filter] at hσ
          have hlast_σ := twoDotOneMachine_fixed_apply_last hσ.2
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, by
            rw [twoDotOneMachine_extendLast_of_apply_last hlast_σ, hσ.2]⟩, ?_⟩
          have hsym : σ.symm (Fin.last (n + 1)) = Fin.last (n + 1) :=
            σ.injective (by simpa using hlast_σ.symm)
          have heq : (extendLast σ).symm ⟨n + 1, by omega⟩ = ⟨n + 1, by omega⟩ := by
            rw [← hcast, extendLast_symm_castSucc, hsym, hcast]
          simp [heq]
        · intro σ₁ _ σ₂ _ h; exact extendLast_injective h
        · intro ω hω
          rw [Finset.mem_filter, Finset.mem_filter] at hω
          obtain ⟨σ, rfl⟩ :=
            exists_extendLast_of_apply_last (twoDotOneMachine_fixed_apply_last hω.1.2)
          have hlast_σ : σ (Fin.last (n + 1)) = Fin.last (n + 1) := by
            have h1 := congrArg (extendLast σ)
              (Fin.ext hω.2 : (extendLast σ).symm ⟨n + 1, by omega⟩ = ⟨n + 1, by omega⟩)
            simp only [Equiv.apply_symm_apply] at h1
            rw [← hcast, extendLast_castSucc] at h1
            exact Fin.castSucc_injective _ h1.symm
          have hfix_σ : twoDotOneMachine σ = σ :=
            extendLast_injective ((twoDotOneMachine_extendLast_of_apply_last hlast_σ).symm.trans
              hω.1.2)
          exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix_σ⟩, rfl⟩
      rw [htop, ih (n + 2) (by omega)]
      have hlow : ∑ j ∈ Finset.range (n + 1),
          (fixedN.filter (fun ω ↦ (ω.symm ⟨n + 1, by omega⟩).val = j)).card =
          ∑ j ∈ Finset.range (n + 1), n.choose j * a007476 (j + 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [card_fixed_fiber_lt hj, ih (j + 1) (by omega)]
      rw [hlow, a007476_add_two n, a007476_add_two (n + 1)]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.choose_succ_succ, add_mul, Finset.sum_add_distrib, Nat.choose_zero_right,
        one_mul]
      have hshift :
          (∑ k ∈ Finset.range (n + 1), n.choose (k + 1) * a007476 (k + 1)) + a007476 0 =
            ∑ k ∈ Finset.range (n + 1), n.choose k * a007476 k := by
        have h1 := (Finset.sum_range_succ' (fun k ↦ n.choose k * a007476 k) (n + 1)).symm
        rw [Nat.choose_zero_right, one_mul] at h1
        rw [h1, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_mul,
          add_zero]
      rw [add_assoc, hshift]

end FixedPointEnumeration

end Papers.arxiv_2411_11914
