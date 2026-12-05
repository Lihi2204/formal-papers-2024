module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunseo Choi, Katelyn Gan, Andrew Li,
   Tiffany Zhu, "On the set partitions that require maximum sorts through the $aba-$avoiding
   stack", arXiv:2403.05113, https://arxiv.org/abs/2403.05113. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05113.Lemma35

/-!
# Bounded Weak Compositions and Lemma 3.6

This module proves **Lemma 3.6** (`lemma_3_6`) from `proofs.tex`
(lines 62–74):

* **Bounded Weak Compositions**: `boundedCompFinset m B S`, unconstrained stars-and-bars
  (`card_boundedCompFinset_of_le`), and single-overflow stars-and-bars
  (`card_boundedCompFinset_two_mul`).
* **Lemma 3.6** (`lemma_3_6`): for fixed $N \ge 3$ and $m \ge 1$, the
  number of inequivalent set partitions `p` with $N(p) = N$, $|\mathrm{ind}_p(p_1)| = m$,
  $|p| = 2(N(p)-1) + |\mathrm{ind}_p(p_1)|$, and $\phi_{aba}^{N(p)-1}(p)$ unsorted is
  $\binom{2N+m-3}{m-1} - m\binom{N+m-3}{m-1}$.
-/

@[expose] public section

namespace Papers.arxiv_2403_05113

section BoundedWeakCompositions

/-- Finite set of weak compositions `cs : List ℕ` of `S` into `m` parts each bounded by `B`. -/
def boundedCompFinset : ℕ → ℕ → ℕ → Finset (List ℕ)
  | 0, _, S => if S = 0 then {[]} else ∅
  | m + 1, B, S =>
    (Finset.range (min B S + 1)).biUnion fun d ↦
      (boundedCompFinset m B (S - d)).map
        ⟨fun xs ↦ d :: xs, fun _ _ h ↦ (List.cons.inj h).2⟩

@[simp]
theorem mem_boundedCompFinset_iff {m B S : ℕ} {cs : List ℕ} :
    cs ∈ boundedCompFinset m B S ↔ cs.length = m ∧ cs.sum = S ∧ ∀ d ∈ cs, d ≤ B := by
  induction m generalizing S cs with
  | zero =>
    unfold boundedCompFinset
    by_cases hS : S = 0
    · subst hS
      cases cs with
      | nil => simp
      | cons d xs => simp
    · simp only [hS, ↓reduceIte, Finset.notMem_empty, false_iff]
      rintro ⟨hlen, hsum, _⟩
      have hnil : cs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      exact hS hsum.symm
  | succ m ih =>
    unfold boundedCompFinset
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
    cases cs with
    | nil =>
      simp
    | cons d xs =>
      refine ⟨?_, ?_⟩
      · rintro ⟨d', hd'_lt, xs', hxs'_mem, heq⟩
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        rw [ih] at hxs'_mem
        rcases hxs'_mem with ⟨hlen, hsum, hbd⟩
        have hd_le_B : d' ≤ B := by omega
        have hd_le_S : d' ≤ S := by omega
        refine ⟨by simp [hlen], by simp [hsum, hd_le_S], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hd_le_B
        · exact hbd x hmem
      · rintro ⟨hlen, hsum, hbd⟩
        simp only [List.length_cons, List.sum_cons] at hlen hsum
        have hd_B : d ≤ B := hbd d List.mem_cons_self
        have hd_S : d ≤ S := by omega
        refine ⟨d, by omega, xs, ?_, rfl⟩
        rw [ih]
        refine ⟨by omega, by omega, fun x hx ↦ hbd x (List.mem_cons_of_mem d hx)⟩

private theorem sum_choose_sub (k S : ℕ) :
    ∑ d ∈ Finset.range (S + 1), (S - d + k).choose k = (S + k + 1).choose (k + 1) := by
  induction S with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hsum :
        ∑ i ∈ Finset.range (n + 1), (n + 1 - (i + 1) + k).choose k =
          ∑ i ∈ Finset.range (n + 1), (n - i + k).choose k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
    rw [hsum, ih, Nat.sub_zero]
    have hstep : (n + 1 + k + 1).choose (k + 1) =
        (n + 1 + k).choose k + (n + 1 + k).choose (k + 1) := by
      rfl
    have heq1 : n + k + 1 = n + 1 + k := by omega
    rw [heq1, hstep, Nat.add_comm]

/-- Stars-and-bars formula when the per-part bound `B` does not constrain the sum `S` (`S ≤ B`). -/
theorem card_boundedCompFinset_of_le {m B S : ℕ} (hm : 1 ≤ m) (hSB : S ≤ B) :
    (boundedCompFinset m B S).card = (S + m - 1).choose (m - 1) := by
  induction m generalizing S with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hset : boundedCompFinset 1 B S = {[S]} := by
        ext cs
        simp only [mem_boundedCompFinset_iff, Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨hlen, hsum, _⟩
          rcases cs with _ | ⟨d, _ | ⟨e, _⟩⟩
          · simp at hlen
          · simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
            exact congrArg (· :: []) hsum
          · simp at hlen
        · rintro rfl
          simp [hSB]
      rw [hset]
      simp
    | succ k =>
      unfold boundedCompFinset
      have hmin : min B S = S := Nat.min_eq_right hSB
      rw [hmin]
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (S + 1))) fun d ↦
          (boundedCompFinset (k + 1) B (S - d)).map
            ⟨fun xs ↦ d :: xs, fun _ _ h ↦ (List.cons.inj h).2⟩ := by
        intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro cs h1 h2
        rcases Finset.mem_map.mp h1 with ⟨xs₁, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨xs₂, _, heq⟩
        exact hne (List.cons.inj heq).1.symm
      rw [Finset.card_biUnion hdisj]
      have hcongr :
          (∑ d ∈ Finset.range (S + 1),
              ((boundedCompFinset (k + 1) B (S - d)).map
                ⟨fun xs ↦ d :: xs, fun _ _ h ↦ (List.cons.inj h).2⟩).card) =
            ∑ d ∈ Finset.range (S + 1), (S - d + k).choose k := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.card_map, ih (by omega) (by omega)]
        simp
      rw [hcongr, sum_choose_sub k S]
      simp [Nat.add_assoc]

/-- Add `val` to the `i`-th entry of a list of natural numbers. -/
def addAt : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | 0, val, x :: xs => (x + val) :: xs
  | i + 1, val, x :: xs => x :: addAt i val xs

/-- Subtract `val` from the `i`-th entry of a list of natural numbers. -/
def subAt : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | 0, val, x :: xs => (x - val) :: xs
  | i + 1, val, x :: xs => x :: subAt i val xs

@[simp]
private theorem length_addAt (i val : ℕ) (cs : List ℕ) : (addAt i val cs).length = cs.length := by
  induction i generalizing cs with
  | zero =>
    cases cs with
    | nil => rfl
    | cons x xs => simp [addAt]
  | succ i ih =>
    cases cs with
    | nil => rfl
    | cons x xs => simp [addAt, ih xs]

@[simp]
private theorem length_subAt (i val : ℕ) (cs : List ℕ) : (subAt i val cs).length = cs.length := by
  induction i generalizing cs with
  | zero =>
    cases cs with
    | nil => rfl
    | cons x xs => simp [subAt]
  | succ i ih =>
    cases cs with
    | nil => rfl
    | cons x xs => simp [subAt, ih xs]

private theorem sum_addAt {i val : ℕ} {cs : List ℕ} (hi : i < cs.length) :
    (addAt i val cs).sum = cs.sum + val := by
  induction i generalizing cs with
  | zero =>
    cases cs with
    | nil => simp at hi
    | cons x xs =>
      simp only [addAt, List.sum_cons]
      omega
  | succ i ih =>
    cases cs with
    | nil => simp at hi
    | cons x xs =>
      simp only [List.length_cons] at hi
      simp only [addAt, List.sum_cons, ih (by omega : i < xs.length)]
      omega

private theorem getElem_addAt_self {i val : ℕ} {cs : List ℕ} (hi : i < cs.length) :
    (addAt i val cs)[i]'(by simpa using hi) = cs[i] + val := by
  induction i generalizing cs with
  | zero =>
    cases cs with
    | nil => simp at hi
    | cons x xs => rfl
  | succ i ih =>
    cases cs with
    | nil => simp at hi
    | cons x xs =>
      simp only [List.length_cons] at hi
      exact ih (by omega)

private theorem getElem_addAt_ne {i j val : ℕ} {cs : List ℕ}
    (hj : j < cs.length) (hne : j ≠ i) :
    (addAt i val cs)[j]'(by simpa using hj) = cs[j] := by
  induction i generalizing j cs with
  | zero =>
    cases cs with
    | nil => simp at hj
    | cons x xs =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j => rfl
  | succ i ih =>
    cases cs with
    | nil => simp at hj
    | cons x xs =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.length_cons] at hj
        exact ih (by omega) (by omega)

private theorem subAt_addAt (i val : ℕ) (cs : List ℕ) :
    subAt i val (addAt i val cs) = cs := by
  induction i generalizing cs with
  | zero =>
    cases cs with
    | nil => rfl
    | cons x xs => simp [addAt, subAt]
  | succ i ih =>
    cases cs with
    | nil => rfl
    | cons x xs => simp [addAt, subAt, ih xs]

private theorem addAt_subAt {i val : ℕ} {cs : List ℕ} (hi : i < cs.length) (hle : val ≤ cs[i]) :
    addAt i val (subAt i val cs) = cs := by
  induction i generalizing cs with
  | zero =>
    cases cs with
    | nil => simp at hi
    | cons x xs =>
      simp only [List.getElem_cons_zero] at hle
      simp [subAt, addAt, Nat.sub_add_cancel hle]
  | succ i ih =>
    cases cs with
    | nil => simp at hi
    | cons x xs =>
      simp only [List.length_cons] at hi
      simp only [List.getElem_cons_succ] at hle
      simp [subAt, addAt, ih (by omega) hle]

private theorem sum_subAt {i val : ℕ} {cs : List ℕ} (hi : i < cs.length) (hle : val ≤ cs[i]) :
    (subAt i val cs).sum = cs.sum - val := by
  have h1 := sum_addAt (i := i) (val := val) (cs := subAt i val cs) (by simpa using hi)
  rw [addAt_subAt hi hle] at h1
  omega

private theorem mem_le_sum {d : ℕ} {cs : List ℕ} (hd : d ∈ cs) : d ≤ cs.sum := by
  induction cs with
  | nil => cases hd
  | cons x xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hd with rfl | hmem
    · omega
    · have h := ih hmem
      omega

/-- Single-overflow stars-and-bars formula: weak compositions of `2 * k` into `m ≥ 1` parts each
at most `k` (`1 ≤ k`), counted by subtracting the `m` disjoint overflow fibers. -/
theorem card_boundedCompFinset_two_mul {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (boundedCompFinset m k (2 * k)).card =
      (2 * k + m - 1).choose (m - 1) - m * (k + m - 2).choose (m - 1) := by
  let U := boundedCompFinset m (2 * k) (2 * k)
  let Bset := boundedCompFinset m k (2 * k)
  let O := U.filter fun cs ↦ ¬ ∀ d ∈ cs, d ≤ k
  have hB_eq : Bset = U.filter (fun cs ↦ ∀ d ∈ cs, d ≤ k) := by
    ext cs
    simp only [Bset, U, mem_boundedCompFinset_iff, Finset.mem_filter]
    refine ⟨fun ⟨hl, hs, hbd⟩ ↦ ⟨⟨hl, hs, fun d hd ↦ le_trans (hbd d hd) (by omega)⟩, hbd⟩,
      fun ⟨⟨hl, hs, _⟩, hbd⟩ ↦ ⟨hl, hs, hbd⟩⟩
  have hU_union : U = Bset ∪ O := by
    ext cs
    simp only [hB_eq, O, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_cases hp : ∀ d ∈ cs, d ≤ k
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨h, hp⟩
    · rcases h with ⟨hu, _⟩ | ⟨hu, _⟩
      · exact hu
      · exact hu
  have hdisj_BO : Disjoint Bset O := by
    rw [hB_eq]
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hU_card_split : U.card = Bset.card + O.card := by
    rw [hU_union, Finset.card_union_of_disjoint hdisj_BO]
  let fiber : ℕ → Finset (List ℕ) := fun i ↦
    (boundedCompFinset m (2 * k) (k - 1)).image (addAt i (k + 1))
  have hO_eq : O = (Finset.range m).biUnion fiber := by
    ext cs'
    simp only [O, U, Finset.mem_filter, mem_boundedCompFinset_iff, Finset.mem_biUnion,
      Finset.mem_range, fiber, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hlen, hsum, _⟩, hnot⟩
      push Not at hnot
      obtain ⟨d, hd_mem, hd_gt⟩ := hnot
      obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hd_mem
      have hi_m : i < m := hlen ▸ hi_lt
      let cs := subAt i (k + 1) cs'
      refine ⟨i, hi_m, cs, ?_, addAt_subAt hi_lt (by omega)⟩
      have hcs_sum : cs.sum = k - 1 := by
        dsimp [cs]
        rw [sum_subAt hi_lt (by omega), hsum]
        omega
      refine ⟨by simp [cs, hlen], hcs_sum, fun x hx ↦ ?_⟩
      exact le_trans (mem_le_sum hx) (by omega)
    · rintro ⟨i, hi_m, cs, hcs_mem, rfl⟩
      rcases hcs_mem with ⟨hlen, hsum, _⟩
      have hi_lt : i < cs.length := hlen.symm ▸ hi_m
      have hsum' : (addAt i (k + 1) cs).sum = 2 * k := by
        rw [sum_addAt hi_lt, hsum]
        omega
      refine ⟨⟨by simp [hlen], hsum', fun x hx ↦ le_trans (mem_le_sum hx) (by omega)⟩, ?_⟩
      intro hall
      have hi_mem : (addAt i (k + 1) cs)[i]'(by simpa using hi_lt) ∈ addAt i (k + 1) cs :=
        List.getElem_mem _
      have hle := hall _ hi_mem
      rw [getElem_addAt_self hi_lt] at hle
      omega
  have hdisj_fib : Set.PairwiseDisjoint (↑(Finset.range m)) fiber := by
    intro i₁ hi₁ i₂ hi₂ hne
    simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro cs' h1 h2
    rcases Finset.mem_image.mp h1 with ⟨cs₁, hcs₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨cs₂, hcs₂, heq⟩
    rw [mem_boundedCompFinset_iff] at hcs₁ hcs₂
    have hi₁_lt1 : i₁ < cs₁.length := hcs₁.1.symm ▸ hi₁
    have hi₁_lt2 : i₁ < cs₂.length := hcs₂.1.symm ▸ hi₁
    have hget1 : (addAt i₁ (k + 1) cs₁)[i₁]'(by simpa using hi₁_lt1) = cs₁[i₁] + (k + 1) :=
      getElem_addAt_self hi₁_lt1
    have hget2 : (addAt i₂ (k + 1) cs₂)[i₁]'(by simpa using hi₁_lt2) = cs₂[i₁] :=
      getElem_addAt_ne hi₁_lt2 hne
    have hcs₂_le : cs₂[i₁] ≤ k - 1 := by
      have hm_el : cs₂[i₁] ∈ cs₂ := List.getElem_mem _
      exact le_trans (mem_le_sum hm_el) (by omega)
    have heq_idx : (addAt i₂ (k + 1) cs₂)[i₁]'(by simpa using hi₁_lt2) =
        (addAt i₁ (k + 1) cs₁)[i₁]'(by simpa using hi₁_lt1) := by
      simp only [heq]
    omega
  have hO_card : O.card = m * (k + m - 2).choose (m - 1) := by
    rw [hO_eq, Finset.card_biUnion hdisj_fib]
    have hfib_card : ∀ i ∈ Finset.range m,
        (fiber i).card = (k + m - 2).choose (m - 1) := by
      intro i _
      dsimp [fiber]
      have hinj : Set.InjOn (addAt i (k + 1)) (boundedCompFinset m (2 * k) (k - 1)) := by
        intro a _ b _ hab
        have h := congrArg (subAt i (k + 1)) hab
        rwa [subAt_addAt, subAt_addAt] at h
      rw [Finset.card_image_of_injOn hinj, card_boundedCompFinset_of_le hm (by omega)]
      have hidx : k - 1 + m - 1 = k + m - 2 := by omega
      rw [hidx]
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hU_card : U.card = (2 * k + m - 1).choose (m - 1) :=
    card_boundedCompFinset_of_le hm (le_refl _)
  rw [hU_card, hO_card] at hU_card_split
  dsimp [Bset] at hU_card_split
  omega

end BoundedWeakCompositions

section ChunkSplittingAndLemma36

variable {A B : Type*}

/-- Split a word `u` sequentially into contiguous chunks of prescribed lengths `cs`. -/
def splitChunks : List A → List ℕ → List (List A)
  | _, [] => []
  | u, d :: ds => u.take d :: splitChunks (u.drop d) ds

@[simp]
theorem length_splitChunks (u : List A) (cs : List ℕ) :
    (splitChunks u cs).length = cs.length := by
  induction cs generalizing u with
  | nil => rfl
  | cons d ds ih => simp [splitChunks, ih]

theorem flatten_splitChunks_of_sum_eq {u : List A} {cs : List ℕ} (hsum : cs.sum = u.length) :
    (splitChunks u cs).flatten = u := by
  induction cs generalizing u with
  | nil =>
    simp only [List.sum_nil] at hsum
    exact (List.eq_nil_of_length_eq_zero hsum.symm).symm
  | cons d ds ih =>
    simp only [List.sum_cons] at hsum
    simp only [splitChunks, List.flatten_cons]
    have hrem : ds.sum = (u.drop d).length := by
      simp only [List.length_drop]
      omega
    rw [ih hrem, List.take_append_drop]

theorem map_length_splitChunks_of_sum_le {u : List A} {cs : List ℕ} (hsum : cs.sum ≤ u.length) :
    (splitChunks u cs).map List.length = cs := by
  induction cs generalizing u with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.sum_cons] at hsum
    simp only [splitChunks, List.map_cons, List.length_take]
    have hd : min d u.length = d := Nat.min_eq_left (by omega)
    have hrem : ds.sum ≤ (u.drop d).length := by
      simp only [List.length_drop]
      omega
    rw [hd, ih hrem]

theorem splitChunks_flatten (ts : List (List A)) :
    splitChunks ts.flatten (ts.map List.length) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatten_cons, List.map_cons, splitChunks, List.take_left, List.drop_left, ih]

theorem splitChunks_map (f : A → B) (u : List A) (cs : List ℕ) :
    splitChunks (u.map f) cs = (splitChunks u cs).map (List.map f) := by
  induction cs generalizing u with
  | nil => rfl
  | cons d ds ih =>
    simp only [splitChunks, List.map_cons, ← List.map_take, ← List.map_drop, ih]

private theorem mem_splitChunks_exists_drop_take {u c : List A} {cs : List ℕ}
    (hc : c ∈ splitChunks u cs) :
    ∃ pos : ℕ, ∃ d ∈ cs, c = (u.drop pos).take d := by
  induction cs generalizing u with
  | nil => cases hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact ⟨0, d, List.mem_cons_self, by simp⟩
    · obtain ⟨pos, d', hd', rfl⟩ := ih hmem
      refine ⟨d + pos, d', List.mem_cons_of_mem d hd', ?_⟩
      rw [List.drop_drop]

private theorem nodup_drop_take_double {v : List A} (hv : v.Nodup) (pos d : ℕ)
    (hd : d ≤ v.length) : (((v ++ v).drop pos).take d).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
  apply Fin.ext
  dsimp only at heq ⊢
  by_contra hne
  have hw_len : (((v ++ v).drop pos).take d).length ≤ d := List.length_take_le _ _
  have hw_drop : (((v ++ v).drop pos).take d).length ≤ ((v ++ v).drop pos).length :=
    List.length_take_le' _ _
  have hvv_len : pos + (((v ++ v).drop pos).take d).length ≤ (v ++ v).length := by
    simp only [List.length_drop] at hw_drop
    omega
  have hvv_sum : (v ++ v).length = v.length + v.length := List.length_append
  have hget : ∀ (idx : ℕ) (hidx : idx < (((v ++ v).drop pos).take d).length),
      (((v ++ v).drop pos).take d)[idx] = (v ++ v)[pos + idx]'(by omega) := by
    intro idx hidx
    rw [List.getElem_take, List.getElem_drop]
  rcases Nat.lt_trichotomy i j with hij | heq_ij | hji
  · have h1 := (hget i hi).symm.trans (heq.trans (hget j hj))
    have hsh := eq_shift_of_double_nodup (A := A) (q := v ++ v) (v := v) rfl hv rfl
      (i := pos + i) (j := pos + j) (by omega) (by omega) h1
    omega
  · exact hne heq_ij
  · have h1 := (hget j hj).symm.trans (heq.symm.trans (hget i hi))
    have hsh := eq_shift_of_double_nodup (A := A) (q := v ++ v) (v := v) rfl hv rfl
      (i := pos + j) (j := pos + i) (by omega) (by omega) h1
    omega

/-- Join chunks `s₁, …, s_m` with a single leading separator `[p₁] ++ s₁ ++ ⋯ ++ [p₁] ++ s_m`. -/
def joinWithSep (p₁ : A) (ss : List (List A)) : List A :=
  blockDecompWord p₁ (ss.map fun s ↦ (1, s)) 0

@[simp]
theorem joinWithSep_nil (p₁ : A) : joinWithSep p₁ [] = [] :=
  rfl

@[simp]
theorem joinWithSep_cons (p₁ : A) (s : List A) (ss : List (List A)) :
    joinWithSep p₁ (s :: ss) = [p₁] ++ s ++ joinWithSep p₁ ss :=
  rfl

theorem joinWithSep_append (p₁ : A) (ss₁ ss₂ : List (List A)) :
    joinWithSep p₁ (ss₁ ++ ss₂) = joinWithSep p₁ ss₁ ++ joinWithSep p₁ ss₂ := by
  induction ss₁ with
  | nil => simp
  | cons s ss ih => simp [ih, List.append_assoc]

theorem joinWithSep_map (f : A → B) (p₁ : A) (ss : List (List A)) :
    (joinWithSep p₁ ss).map f = joinWithSep (f p₁) (ss.map (List.map f)) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [ih]

theorem length_joinWithSep (p₁ : A) (ss : List (List A)) :
    (joinWithSep p₁ ss).length = ss.flatten.length + ss.length := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [joinWithSep_cons]
    simp only [List.length_append, List.length_cons, List.length_nil, List.flatten_cons, ih]
    omega

theorem mem_joinWithSep_iff {p₁ x : A} {ss : List (List A)} (hss : ss ≠ []) :
    x ∈ joinWithSep p₁ ss ↔ x = p₁ ∨ x ∈ ss.flatten := by
  induction ss with
  | nil => exact absurd rfl hss
  | cons s ss ih =>
    cases ss with
    | nil =>
      simp
    | cons s₂ ss' =>
      rw [joinWithSep_cons]
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
        ih (List.cons_ne_nil _ _), List.flatten_cons]
      refine ⟨?_, ?_⟩
      · rintro ((rfl | hxs) | (rfl | hrest))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hxs)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hrest)
      · rintro (rfl | (hxs | hrest))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr hxs)
        · exact Or.inr (Or.inr hrest)

theorem count_sep_joinWithSep [DecidableEq A] {p₁ : A} {ss : List (List A)}
    (hnot : ∀ s ∈ ss, p₁ ∉ s) :
    (joinWithSep p₁ ss).count p₁ = ss.length := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have hs : p₁ ∉ s := hnot s List.mem_cons_self
    have hss : ∀ t ∈ ss, p₁ ∉ t := fun t ht ↦ hnot t (List.mem_cons_of_mem s ht)
    simp only [joinWithSep_cons, List.count_append, List.count_singleton_self,
      List.count_eq_zero_of_not_mem hs, ih hss, List.length_cons]
    omega

theorem count_other_joinWithSep [DecidableEq A] {p₁ c : A} {ss : List (List A)} (hne : c ≠ p₁) :
    (joinWithSep p₁ ss).count c = ss.flatten.count c := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [joinWithSep_cons]
    simp [List.count_cons_of_ne (Ne.symm hne), List.count_append, ih]

theorem phiAba_joinWithSep [DecidableEq A] {p₁ : A} {ss : List (List A)}
    (hnot : ∀ s ∈ ss, p₁ ∉ s) :
    phiAba (joinWithSep p₁ ss) = (ss.map phiAba).flatten ++ List.replicate ss.length p₁ := by
  unfold joinWithSep
  have h := lemma_2_1 p₁ (ss.map fun s ↦ (1, s)) 0
    (by
      intro c hc
      rcases List.mem_map.mp hc with ⟨_, _, rfl⟩
      omega)
    (by
      intro c hc
      rcases List.mem_map.mp hc with ⟨s, hs, rfl⟩
      exact hnot s hs)
  have h1 : (ss.map fun s ↦ (1, s)).map (fun c ↦ phiAba c.2) = ss.map phiAba := by
    rw [List.map_map]
    rfl
  have h2 : ((ss.map fun s ↦ (1, s)).map Prod.fst).sum + 0 = ss.length := by
    rw [Nat.add_zero]
    clear h h1 hnot
    induction ss with
    | nil => rfl
    | cons _ ss ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]
  rw [h, h1, h2]

/-- Split a word on occurrences of `a`, returning the prefix before the first `a` and the chunks
after each `a`. -/
def splitOnSep [DecidableEq A] (a : A) : List A → List A × List (List A)
  | [] => ([], [])
  | x :: xs =>
    let res := splitOnSep a xs
    if x = a then ([], res.1 :: res.2) else (x :: res.1, res.2)

private theorem splitOnSep_properties [DecidableEq A] (a : A) (xs : List A) :
    a ∉ (splitOnSep a xs).1 ∧ (∀ s ∈ (splitOnSep a xs).2, a ∉ s) ∧
      (splitOnSep a xs).1 ++ joinWithSep a (splitOnSep a xs).2 = xs := by
  induction xs with
  | nil => simp [splitOnSep]
  | cons x xs ih =>
    rcases ih with ⟨h1, h2, h3⟩
    by_cases hxa : x = a
    · subst hxa
      simp only [splitOnSep, ↓reduceIte, List.not_mem_nil, not_false_eq_true, List.nil_append,
        joinWithSep_cons, true_and]
      refine ⟨?_, by simp [h3]⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact h1
      · exact h2 s hmem
    · simp only [splitOnSep, hxa, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨⟨Ne.symm hxa, h1⟩, h2, by simp [h3]⟩

/-- Extract gap lengths between occurrences of `0` in a word over `ℕ`. -/
def zeroGapLengths : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | x :: xs =>
    let res := zeroGapLengths xs
    if x = 0 then (0, res.1 :: res.2) else (res.1 + 1, res.2)

private theorem zeroGapLengths_append_no_zero {s ys : List ℕ} (hs : 0 ∉ s) :
    zeroGapLengths (s ++ ys) = (s.length + (zeroGapLengths ys).1, (zeroGapLengths ys).2) := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    have hx0 : x ≠ 0 := fun h ↦ hs (h ▸ List.mem_cons_self)
    have hxs0 : 0 ∉ xs := fun h ↦ hs (List.mem_cons_of_mem x h)
    simp only [List.cons_append, zeroGapLengths, hx0, ↓reduceIte, ih hxs0, List.length_cons]
    exact Prod.ext (by omega) rfl

private theorem zeroGapLengths_joinWithSep {ss : List (List ℕ)} (hnot : ∀ s ∈ ss, 0 ∉ s) :
    zeroGapLengths (joinWithSep 0 ss) = (0, ss.map List.length) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have hs : 0 ∉ s := hnot s List.mem_cons_self
    have hss : ∀ t ∈ ss, 0 ∉ t := fun t ht ↦ hnot t (List.mem_cons_of_mem s ht)
    change zeroGapLengths (0 :: (s ++ joinWithSep 0 ss)) = _
    simp only [zeroGapLengths, ↓reduceIte, zeroGapLengths_append_no_zero hs, ih hss,
      Nat.add_zero, List.map_cons]

private theorem zeroGapLengths_eq_of_zero_iff {p q : List ℕ} (hlen : p.length = q.length)
    (h0 : ∀ (i : ℕ) (hi : i < p.length), p[i] = 0 ↔ q[i]'(hi.trans_eq hlen) = 0) :
    zeroGapLengths p = zeroGapLengths q := by
  induction p generalizing q with
  | nil =>
    have hq : q = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hq
    rfl
  | cons x xs ih =>
    cases q with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      have hxy : x = 0 ↔ y = 0 := h0 0 (by simp)
      have hrest : zeroGapLengths xs = zeroGapLengths ys :=
        ih (by omega) fun i hi ↦ h0 (i + 1) (by simp [hi])
      simp only [zeroGapLengths, hrest]
      by_cases hx : x = 0
      · have hy : y = 0 := hxy.mp hx
        simp [hx, hy]
      · have hy : y ≠ 0 := fun h ↦ hx (hxy.mpr h)
        simp [hx, hy]

private theorem sum_toFinset_count [DecidableEq A] (l : List A) :
    ∑ x ∈ l.toFinset, l.count x = l.length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · have hfin : (a :: xs).toFinset = xs.toFinset := by
        ext y
        simp only [List.mem_toFinset, List.mem_cons]
        exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ ha) id, Or.inr⟩
      have ham : a ∈ xs.toFinset := List.mem_toFinset.mpr ha
      rw [hfin, ← Finset.insert_erase ham, Finset.sum_insert (Finset.notMem_erase a _)]
      have hsum_er :
          ∑ x ∈ xs.toFinset.erase a, (a :: xs).count x =
            ∑ x ∈ xs.toFinset.erase a, xs.count x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        exact List.count_cons_of_ne (Ne.symm (Finset.mem_erase.mp hx).1)
      rw [hsum_er, List.count_cons_self]
      have hxs_split :
          xs.count a + ∑ x ∈ xs.toFinset.erase a, xs.count x =
            ∑ x ∈ xs.toFinset, xs.count x := by
        conv_rhs => rw [← Finset.insert_erase ham, Finset.sum_insert (Finset.notMem_erase a _)]
      have hlen : (a :: xs).length = xs.length + 1 := rfl
      omega
    · have hfin : (a :: xs).toFinset = insert a xs.toFinset := by simp
      have hanot : a ∉ xs.toFinset := by simpa using ha
      rw [hfin, Finset.sum_insert hanot, List.count_cons_self, List.count_eq_zero_of_not_mem ha]
      have hsum_xs :
          ∑ x ∈ xs.toFinset, (a :: xs).count x = ∑ x ∈ xs.toFinset, xs.count x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ a := fun h ↦ hanot (h ▸ hx)
        exact List.count_cons_of_ne (Ne.symm hne)
      rw [hsum_xs, ih, List.length_cons]
      omega

/-- Predicate on `List A` specifying the words counted in **Lemma 3.6** (`N(p) = N`,
`|\mathrm{ind}_p(p_1)| = m`). -/
def IsLemma36Word [DecidableEq A] (N m : ℕ) (p : List A) : Prop :=
  numAlphabets p = N ∧
    ¬ IsSorted (phiAbaIter (numAlphabets p - 1) p) ∧
    ∃ hp : 0 < p.length,
      (indSingleton p (p[0]'hp)).card = m ∧
        p.length = 2 * (numAlphabets p - 1) + (indSingleton p (p[0]'hp)).card

theorem isLemma36Word_map_injective [DecidableEq A] [DecidableEq B] {f : A → B}
    (hf : Function.Injective f) (N m : ℕ) (p : List A) :
    IsLemma36Word N m (p.map f) ↔ IsLemma36Word N m p := by
  unfold IsLemma36Word
  rw [numAlphabets_map_injective hf, phiAbaIter_map_injective hf, isSorted_map_injective hf]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨?_, ?_⟩
  · rintro ⟨hmap_pos, hcard, hlen⟩
    have hp : 0 < p.length := by simpa using hmap_pos
    have h0 : (p.map f)[0]'hmap_pos = f (p[0]'hp) := List.getElem_map _
    rw [h0, indSingleton_map_injective hf] at hcard hlen
    rw [List.length_map] at hlen
    exact ⟨hp, hcard, hlen⟩
  · rintro ⟨hp, hcard, hlen⟩
    have hmap_pos : 0 < (p.map f).length := by simp [hp]
    have h0 : (p.map f)[0]'hmap_pos = f (p[0]'hp) := List.getElem_map _
    refine ⟨hmap_pos, ?_, ?_⟩
    · rw [h0, indSingleton_map_injective hf]
      exact hcard
    · rw [h0, indSingleton_map_injective hf, List.length_map]
      exact hlen

theorem isLemma36Word_of_wordEquiv [DecidableEq A] {N m : ℕ} {p q : List A} (h : WordEquiv p q) :
    IsLemma36Word N m p ↔ IsLemma36Word N m q := by
  rcases h with ⟨f, rfl⟩
  exact (isLemma36Word_map_injective f.injective N m p).symm

/-- Pre-canonical representative for **Lemma 3.6** built from chunk lengths `cs`. -/
def word36Raw (N : ℕ) (cs : List ℕ) : List ℕ :=
  let b := List.range' 1 (N - 1)
  joinWithSep 0 ((splitChunks (rev b ++ rev b) cs).map rev)

/-- Canonical RGW representative for **Lemma 3.6** associated to `cs`. -/
def word36 (N : ℕ) (cs : List ℕ) : List ℕ :=
  toRGW (word36Raw N cs)

/-- Finite set of canonical RGWs counted in **Lemma 3.6**. -/
def lemma36RGWFinset (N m : ℕ) : Finset (List ℕ) :=
  (boundedCompFinset m (N - 1) (2 * (N - 1))).image (word36 N)

private theorem mem_flatten_map_rev {x : A} {ts : List (List A)} :
    x ∈ (ts.map rev).flatten ↔ x ∈ ts.flatten := by
  simp only [List.mem_flatten, List.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
    exact ⟨t, ht, List.mem_reverse.mp hx⟩
  · rintro ⟨t, ht, hx⟩
    exact ⟨rev t, ⟨t, ht, rfl⟩, List.mem_reverse.mpr hx⟩

private theorem toRGW_getElem_zero [DecidableEq A] {w : List A} (hw : 0 < w.length) :
    (toRGW w)[0]'(by simpa using hw) = 0 := by
  cases w with
  | nil => simp at hw
  | cons x xs => simp [toRGW_def]

theorem word36_properties {N m : ℕ} {cs : List ℕ} (hN : 3 ≤ N) (hm : 1 ≤ m)
    (hcs : cs ∈ boundedCompFinset m (N - 1) (2 * (N - 1))) :
    IsRGW (word36 N cs) ∧ IsLemma36Word N m (word36 N cs) := by
  rw [mem_boundedCompFinset_iff] at hcs
  rcases hcs with ⟨hcs_len, hcs_sum, hcs_bd⟩
  refine ⟨isRGW_toRGW _, ?_⟩
  have heqv : WordEquiv (word36Raw N cs) (word36 N cs) :=
    wordEquiv_iff_toRGW_eq.mpr (isRGW_toRGW (word36Raw N cs)).symm
  rw [← isLemma36Word_of_wordEquiv heqv]
  let b := List.range' 1 (N - 1)
  let u := rev b ++ rev b
  let ts := splitChunks u cs
  let ss := ts.map rev
  have hb_len : b.length = N - 1 := List.length_range'
  have hb_nd : b.Nodup := List.nodup_range'
  have hrb_nd : (rev b).Nodup := List.nodup_reverse.mpr hb_nd
  have h0_not_b : 0 ∉ b := by simp [b]
  have hu_len : u.length = 2 * (N - 1) := by
    simp only [u, List.length_append, length_rev, hb_len]
    omega
  have hts_flat : ts.flatten = u := flatten_splitChunks_of_sum_eq (hcs_sum.trans hu_len.symm)
  have hss_len : ss.length = m := by simp [ss, ts, hcs_len]
  have hss_ne : ss ≠ [] := by
    intro hnil
    simp [hnil] at hss_len
    omega
  have h0_not_ss : ∀ s ∈ ss, 0 ∉ s := by
    intro s hs h0s
    have h0_flat : 0 ∈ ss.flatten := List.mem_flatten.mpr ⟨s, hs, h0s⟩
    rw [mem_flatten_map_rev, hts_flat] at h0_flat
    simp only [u, List.mem_append, rev_def, List.mem_reverse] at h0_flat
    exact h0_flat.elim h0_not_b h0_not_b
  have hss_nd : ∀ s ∈ ss, s.Nodup := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    obtain ⟨pos, d, hd_cs, rfl⟩ := mem_splitChunks_exists_drop_take ht
    have hd_le : d ≤ (rev b).length := by
      simp only [length_rev, hb_len]
      exact hcs_bd d hd_cs
    exact List.nodup_reverse.mpr (nodup_drop_take_double hrb_nd pos d hd_le)
  have hw_eq : word36Raw N cs = joinWithSep 0 ss := rfl
  have hw_fin : (word36Raw N cs).toFinset = (List.range N).toFinset := by
    ext x
    simp only [hw_eq, List.mem_toFinset, mem_joinWithSep_iff hss_ne, ss, mem_flatten_map_rev,
      hts_flat, u, List.mem_append, or_self, rev_def, List.mem_reverse]
    rw [← cons_zero_range' (by omega), List.mem_cons]
  have hw_num : numAlphabets (word36Raw N cs) = N := by
    rw [numAlphabets_def]
    rw [hw_fin, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  have hss_flat_len : ss.flatten.length = 2 * (N - 1) := by
    have hl : (ss.map List.length) = (ts.map List.length) := by
      simp [ss, List.map_map]
    rw [List.length_flatten, hl, map_length_splitChunks_of_sum_le (by omega), hcs_sum]
  have hw_len : (word36Raw N cs).length = 2 * (N - 1) + m := by
    rw [hw_eq, length_joinWithSep, hss_flat_len, hss_len]
  have hw_pos : 0 < (word36Raw N cs).length := by omega
  have hw0 : (word36Raw N cs)[0]'hw_pos = 0 := by
    cases hss_exist : ss with
    | nil => exact absurd hss_exist hss_ne
    | cons s₀ ss' => simp [hw_eq, hss_exist]
  have hphi_w : phiAba (word36Raw N cs) = u ++ List.replicate m 0 := by
    rw [hw_eq, phiAba_joinWithSep h0_not_ss, hss_len]
    have hmap_phi : ss.map phiAba = ts := by
      dsimp [ss]
      rw [List.map_map]
      have hid : ∀ t ∈ ts, (phiAba ∘ rev) t = t := by
        intro t ht
        have hr_nd : (rev t).Nodup := hss_nd (rev t) (List.mem_map_of_mem ht)
        simp [Function.comp_apply, phiAba_nodup hr_nd]
      simpa using List.map_congr_left hid
    rw [hmap_phi, hts_flat]
  have hunsort : ¬ IsSorted (phiAbaIter (N - 1) (word36Raw N cs)) := by
    have hstep : phiAbaIter (N - 1) (word36Raw N cs) =
        phiAbaIter ((N - 1) - 1) (u ++ List.replicate m 0) := by
      conv_lhs => rw [show N - 1 = ((N - 1) - 1) + 1 by omega, phiAbaIter_succ, hphi_w]
    rw [hstep]
    have hnum_u : numAlphabets u = N - 1 := by
      rw [numAlphabets_def]
      rw [List.toFinset_append, Finset.union_idempotent, toFinset_rev,
        List.toFinset_card_of_nodup hb_nd, hb_len]
    apply (tail_unsorted_iff_double (by omega) hm hnum_u (le_of_eq hu_len)
      (by simp [u, rev_def, h0_not_b])).mpr
    have htake : u.take (N - 1) = rev b := by
      have hrl : (rev b).length = N - 1 := by simp [hb_len]
      simp [u, hrl]
    rw [htake]
    exact ⟨rfl, hrb_nd⟩
  refine ⟨hw_num, by rwa [hw_num], hw_pos, ?_, ?_⟩
  · rw [hw0, card_indSingleton, hw_eq, count_sep_joinWithSep h0_not_ss, hss_len]
  · rw [hw0, card_indSingleton, hw_eq, count_sep_joinWithSep h0_not_ss, hss_len, ← hw_eq, hw_num]
    exact hw_len

private theorem word36_injOn {N m : ℕ} (hm : 1 ≤ m) :
    Set.InjOn (word36 N) (boundedCompFinset m (N - 1) (2 * (N - 1))) := by
  have hleft_inv : ∀ cs ∈ boundedCompFinset m (N - 1) (2 * (N - 1)),
      (zeroGapLengths (word36 N cs)).2 = cs := by
    intro cs hcs
    rw [mem_boundedCompFinset_iff] at hcs
    rcases hcs with ⟨hcs_len, hcs_sum, _⟩
    let b := List.range' 1 (N - 1)
    let u := rev b ++ rev b
    let ts := splitChunks u cs
    let ss := ts.map rev
    have hu_len : u.length = 2 * (N - 1) := by
      simp only [u, b, List.length_append, length_rev, List.length_range']
      omega
    have hts_flat : ts.flatten = u := flatten_splitChunks_of_sum_eq (hcs_sum.trans hu_len.symm)
    have h0_not_b : 0 ∉ b := by simp [b]
    have h0_not_ss : ∀ s ∈ ss, 0 ∉ s := by
      intro s hs h0s
      have h0_flat : 0 ∈ ss.flatten := List.mem_flatten.mpr ⟨s, hs, h0s⟩
      rw [mem_flatten_map_rev, hts_flat] at h0_flat
      simp only [u, List.mem_append, rev_def, List.mem_reverse] at h0_flat
      exact h0_flat.elim h0_not_b h0_not_b
    have hss_len : ss.length = m := by simp [ss, ts, hcs_len]
    let w := word36Raw N cs
    have hw_pos : 0 < w.length := by
      change 0 < (joinWithSep 0 ss).length
      rw [length_joinWithSep]
      omega
    have hw0 : w[0]'hw_pos = 0 := by
      cases hss_eq : ss with
      | nil =>
        simp [hss_eq] at hss_len
        omega
      | cons s₀ ss' =>
        change (joinWithSep 0 ss)[0]'hw_pos = 0
        simp [hss_eq]
    have hrgw0 : (toRGW w)[0]'(by simpa using hw_pos) = 0 := toRGW_getElem_zero hw_pos
    have hzero_eq : zeroGapLengths (word36 N cs) = zeroGapLengths w := by
      apply zeroGapLengths_eq_of_zero_iff (by simp [word36, w])
      intro i hi
      have hiw : i < w.length := by simpa [word36, w] using hi
      change (toRGW w)[i]'(by simpa using hiw) = 0 ↔ w[i]'hiw = 0
      conv_lhs => rw [← hrgw0]
      conv_rhs => rw [← hw0]
      exact toRGW_getElem_eq_iff w hiw hw_pos
    rw [hzero_eq]
    change (zeroGapLengths (joinWithSep 0 ss)).2 = cs
    rw [zeroGapLengths_joinWithSep h0_not_ss]
    simp only [ss, ts, List.map_map]
    have hl : (List.length ∘ rev : List ℕ → ℕ) = List.length := by
      funext t
      exact length_rev t
    rw [hl, map_length_splitChunks_of_sum_le (by omega)]
  intro cs₁ h₁ cs₂ h₂ heq
  rw [← hleft_inv cs₁ h₁, ← hleft_inv cs₂ h₂, heq]

theorem card_lemma36RGWFinset {N m : ℕ} (hN : 3 ≤ N) (hm : 1 ≤ m) :
    (lemma36RGWFinset N m).card =
      (2 * N + m - 3).choose (m - 1) - m * (N + m - 3).choose (m - 1) := by
  unfold lemma36RGWFinset
  rw [Finset.card_image_of_injOn (word36_injOn hm),
    card_boundedCompFinset_two_mul hm (by omega : 1 ≤ N - 1)]
  have h1 : 2 * (N - 1) + m - 1 = 2 * N + m - 3 := by omega
  have h2 : N - 1 + m - 2 = N + m - 3 := by omega
  rw [h1, h2]

theorem mem_lemma36RGWFinset_iff {N m : ℕ} (hN : 3 ≤ N) (hm : 1 ≤ m) (r : List ℕ) :
    r ∈ lemma36RGWFinset N m ↔ IsRGW r ∧ IsLemma36Word N m r := by
  refine ⟨?_, ?_⟩
  · intro hr
    simp only [lemma36RGWFinset, Finset.mem_image] at hr
    rcases hr with ⟨cs, hcs, rfl⟩
    exact word36_properties hN hm hcs
  · rintro ⟨hrgw, hnum, hunsort, hr_pos, hp₁_card, hr_len⟩
    rw [hnum, hp₁_card] at hr_len
    rw [hnum] at hunsort
    have hC0 : clumpedCount r = 0 := by
      simpa [hnum] using corollary_2_3 (by rwa [hnum]) (Nat.zero_le _)
    have hC1 : clumpedCount (phiAba r) = 1 := by
      simpa [hnum] using corollary_2_3 (by rwa [hnum]) (by omega : 1 ≤ numAlphabets r)
    cases r with
    | nil => simp at hr_pos
    | cons p₁ xs =>
      simp only [List.getElem_cons_zero] at hp₁_card
      rw [card_indSingleton] at hp₁_card
      have hcnt2 : ∀ a ∈ p₁ :: xs, a ≠ p₁ → (p₁ :: xs).count a = 2 := by
        have hge2 : ∀ a ∈ (p₁ :: xs).toFinset.erase p₁, 2 ≤ (p₁ :: xs).count a := by
          intro a ha
          have hamem : a ∈ p₁ :: xs := List.mem_toFinset.mp (Finset.mem_erase.mp ha).2
          by_contra hlt2
          have hcl : IsClumped (p₁ :: xs) a := isClumped_of_count_le_one (by omega)
          have hpos : 0 < clumpedCount (p₁ :: xs) :=
            Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hamem, hcl⟩⟩
          omega
        have hp₁_mem_fin : p₁ ∈ (p₁ :: xs).toFinset := List.mem_toFinset.mpr List.mem_cons_self
        have hsum_tot := sum_toFinset_count (p₁ :: xs)
        rw [← Finset.insert_erase hp₁_mem_fin,
          Finset.sum_insert (Finset.notMem_erase p₁ _), hp₁_card, hr_len] at hsum_tot
        have hcard_er : ((p₁ :: xs).toFinset.erase p₁).card = N - 1 := by
          rw [Finset.card_erase_of_mem hp₁_mem_fin]
          change numAlphabets (p₁ :: xs) - 1 = N - 1
          omega
        have hsum_const : ∑ _ ∈ (p₁ :: xs).toFinset.erase p₁, 2 = 2 * (N - 1) := by
          rw [Finset.sum_const, hcard_er, smul_eq_mul, Nat.mul_comm]
        intro a ha hne
        have ha_er : a ∈ (p₁ :: xs).toFinset.erase p₁ :=
          Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr ha⟩
        have hge := hge2 a ha_er
        by_contra hne2
        have hgt : 2 < (p₁ :: xs).count a := by omega
        have hlt_sum :
            ∑ x ∈ (p₁ :: xs).toFinset.erase p₁, 2 <
              ∑ x ∈ (p₁ :: xs).toFinset.erase p₁, (p₁ :: xs).count x :=
          Finset.sum_lt_sum hge2 ⟨a, ha_er, hgt⟩
        omega
      obtain ⟨hcur_no, hrest_no, hjoin_xs⟩ := splitOnSep_properties p₁ xs
      let ss := (splitOnSep p₁ xs).1 :: (splitOnSep p₁ xs).2
      have hss_no : ∀ s ∈ ss, p₁ ∉ s := by
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact hcur_no
        · exact hrest_no s hmem
      have hr_join : p₁ :: xs = joinWithSep p₁ ss := by
        simp [ss, joinWithSep_cons, hjoin_xs]
      have hss_len : ss.length = m := by
        have h := count_sep_joinWithSep hss_no
        rw [← hr_join, hp₁_card] at h
        exact h.symm
      have hphi_r_base : phiAba (p₁ :: xs) =
          (ss.map phiAba).flatten ++ List.replicate m p₁ := by
        rw [hr_join, phiAba_joinWithSep hss_no, hss_len]
      have hp₁_not_flat_phi : p₁ ∉ (ss.map phiAba).flatten := by
        intro hp
        rcases List.mem_flatten.mp hp with ⟨t, ht, hpt⟩
        rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
        exact hss_no s hs (mem_phiAba.mp hpt)
      have hcl_p₁ : IsClumped (phiAba (p₁ :: xs)) p₁ := by
        rw [hphi_r_base, isClumped_iff_exists_replicate]
        exact ⟨(ss.map phiAba).flatten, [], m, hp₁_not_flat_phi, by simp, by simp⟩
      have hss_nd : ∀ s ∈ ss, s.Nodup := by
        intro s hs
        obtain ⟨ss₁, ss₂, hss_eq⟩ := List.append_of_mem hs
        rw [List.nodup_iff_count_le_one]
        intro c
        by_cases hcs : c ∈ s
        · have hcp₁ : c ≠ p₁ := fun h ↦ hss_no s hs (h ▸ hcs)
          have hcr : c ∈ p₁ :: xs := by
            rw [hr_join, mem_joinWithSep_iff (List.cons_ne_nil _ _)]
            exact Or.inr (List.mem_flatten.mpr ⟨s, hs, hcs⟩)
          have hcnt_c2 : ss.flatten.count c = 2 := by
            have h := count_other_joinWithSep (ss := ss) hcp₁
            rw [← hr_join, hcnt2 c hcr hcp₁] at h
            exact h.symm
          by_contra hgt1
          have hs_c2 : 2 ≤ s.count c := by omega
          have hflat_split : ss.flatten = ss₁.flatten ++ s ++ ss₂.flatten := by
            simp [hss_eq, List.append_assoc]
          have hc_sum : ss₁.flatten.count c + s.count c + ss₂.flatten.count c = 2 := by
            rw [← hcnt_c2, hflat_split]
            simp only [List.count_append]
          have hc_ss₁ : c ∉ ss₁.flatten := List.count_eq_zero.mp (by omega)
          have hc_ss₂ : c ∉ ss₂.flatten := List.count_eq_zero.mp (by omega)
          by_cases hcl_s : IsClumped s c
          · have hcl_r : IsClumped (p₁ :: xs) c := by
              have hr_sp : p₁ :: xs =
                  (joinWithSep p₁ ss₁ ++ [p₁]) ++ s ++ joinWithSep p₁ ss₂ := by
                rw [hr_join, hss_eq, joinWithSep_append, joinWithSep_cons]
                simp [List.append_assoc]
              have hpre : c ∉ joinWithSep p₁ ss₁ ++ [p₁] := by
                intro hm
                rcases List.mem_append.mp hm with hm1 | hm2
                · by_cases hne1 : ss₁ = []
                  · subst hne1
                    cases hm1
                  · rcases (mem_joinWithSep_iff hne1).mp hm1 with rfl | hfl
                    · exact hcp₁ rfl
                    · exact hc_ss₁ hfl
                · exact hcp₁ (List.mem_singleton.mp hm2)
              have hpost : c ∉ joinWithSep p₁ ss₂ := by
                intro hm
                by_cases hne2 : ss₂ = []
                · subst hne2
                  cases hm
                · rcases (mem_joinWithSep_iff hne2).mp hm with rfl | hfl
                  · exact hcp₁ rfl
                  · exact hc_ss₂ hfl
              rw [hr_sp]
              exact isClumped_append_around_of_not_mem hpre hpost hcl_s
            have hpos : 0 < clumpedCount (p₁ :: xs) :=
              Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hcr, hcl_r⟩⟩
            omega
          · obtain ⟨z, hz_eq, hz_mem, hz_not_cl⟩ :=
              exists_leftmostNonClumped_of_not_isSorted (fun hsort ↦ hcl_s (hsort c hcs))
            have hz_cl : IsClumped (phiAba s) z := isClumped_phiAba_leftmostNonClumped hz_eq
            have hz_ge2 : 2 ≤ s.count z := count_ge_two_of_not_isClumped hz_not_cl
            have hzp₁ : z ≠ p₁ := fun h ↦ hss_no s hs (h ▸ hz_mem)
            have hzr : z ∈ p₁ :: xs := by
              rw [hr_join, mem_joinWithSep_iff (List.cons_ne_nil _ _)]
              exact Or.inr (List.mem_flatten.mpr ⟨s, hs, hz_mem⟩)
            have hz_cnt2 : ss.flatten.count z = 2 := by
              have h := count_other_joinWithSep (ss := ss) hzp₁
              rw [← hr_join, hcnt2 z hzr hzp₁] at h
              exact h.symm
            have hz_sum : ss₁.flatten.count z + s.count z + ss₂.flatten.count z = 2 := by
              rw [← hz_cnt2, hflat_split]
              simp only [List.count_append]
            have hz_ss₁ : z ∉ ss₁.flatten := List.count_eq_zero.mp (by omega)
            have hz_ss₂ : z ∉ ss₂.flatten := List.count_eq_zero.mp (by omega)
            have hz_phi1 : z ∉ (ss₁.map phiAba).flatten := by
              intro hm
              rcases List.mem_flatten.mp hm with ⟨t, ht, hzt⟩
              rcases List.mem_map.mp ht with ⟨u', hu', rfl⟩
              exact hz_ss₁ (List.mem_flatten.mpr ⟨u', hu', mem_phiAba.mp hzt⟩)
            have hz_phi2 : z ∉ (ss₂.map phiAba).flatten ++ List.replicate m p₁ := by
              intro hm
              rcases List.mem_append.mp hm with hm1 | hm2
              · rcases List.mem_flatten.mp hm1 with ⟨t, ht, hzt⟩
                rcases List.mem_map.mp ht with ⟨u', hu', rfl⟩
                exact hz_ss₂ (List.mem_flatten.mpr ⟨u', hu', mem_phiAba.mp hzt⟩)
              · exact hzp₁ (List.eq_of_mem_replicate hm2)
            have hcl_tot : IsClumped (phiAba (p₁ :: xs)) z := by
              have hsp_phi : phiAba (p₁ :: xs) =
                  (ss₁.map phiAba).flatten ++ phiAba s ++
                    ((ss₂.map phiAba).flatten ++ List.replicate m p₁) := by
                rw [hphi_r_base, hss_eq]
                simp [List.append_assoc]
              rw [hsp_phi]
              exact isClumped_append_around_of_not_mem hz_phi1 hz_phi2 hz_cl
            let S2 : Finset ℕ := {z, p₁}
            have hsub : S2 ⊆ (phiAba (p₁ :: xs)).toFinset.filter
                (fun y ↦ IsClumped (phiAba (p₁ :: xs)) y) := by
              intro y hy
              simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hy
              simp only [Finset.mem_filter, List.mem_toFinset, mem_phiAba]
              rcases hy with rfl | rfl
              · exact ⟨hzr, hcl_tot⟩
              · exact ⟨List.mem_cons_self, hcl_p₁⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair hzp₁] at hle
            change 2 ≤ clumpedCount (phiAba (p₁ :: xs)) at hle
            omega
        · simp [List.count_eq_zero_of_not_mem hcs]
      have hss_len_bd : ∀ s ∈ ss, s.length ≤ N - 1 := by
        intro s hs
        have hsub : s.toFinset ⊆ (p₁ :: xs).toFinset.erase p₁ := by
          intro x hx
          have hxm := List.mem_toFinset.mp hx
          refine Finset.mem_erase.mpr ⟨fun h ↦ hss_no s hs (h ▸ hxm), ?_⟩
          rw [List.mem_toFinset, hr_join, mem_joinWithSep_iff (List.cons_ne_nil _ _)]
          exact Or.inr (List.mem_flatten.mpr ⟨s, hs, hxm⟩)
        rw [← List.toFinset_card_of_nodup (hss_nd s hs)]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr List.mem_cons_self)] at hle
        change s.toFinset.card ≤ numAlphabets (p₁ :: xs) - 1 at hle
        omega
      let q := (ss.map rev).flatten
      have hphi_r : phiAba (p₁ :: xs) = q ++ List.replicate m p₁ := by
        rw [hphi_r_base]
        have hmap_eq : ss.map phiAba = ss.map rev :=
          List.map_congr_left fun s hs ↦ phiAba_nodup (hss_nd s hs)
        rw [hmap_eq]
      have hq_len : q.length = 2 * (N - 1) := by
        have hl1 : (p₁ :: xs).length = ss.flatten.length + m := by
          rw [hr_join, length_joinWithSep, hss_len]
        have hl2 : q.length = ss.flatten.length := by
          simp only [q, List.length_flatten, List.map_map]
          have hfn : (List.length ∘ rev : List ℕ → ℕ) = List.length := by
            funext t
            exact length_rev t
          rw [hfn]
        omega
      have hp₁_not_q : p₁ ∉ q := by
        intro hm
        rw [mem_flatten_map_rev] at hm
        rcases List.mem_flatten.mp hm with ⟨s, hs, hps⟩
        exact hss_no s hs hps
      have hq_fin : q.toFinset = (p₁ :: xs).toFinset.erase p₁ := by
        ext c
        simp only [q, List.mem_toFinset, mem_flatten_map_rev, Finset.mem_erase]
        rw [hr_join, mem_joinWithSep_iff (by simp [ss])]
        refine ⟨fun hc ↦ ⟨?_, Or.inr hc⟩, fun ⟨hcp₁, hcr⟩ ↦ ?_⟩
        · rintro rfl
          rcases List.mem_flatten.mp hc with ⟨s, hs, hps⟩
          exact hss_no s hs hps
        · rcases hcr with rfl | hfl
          · exact absurd rfl hcp₁
          · exact hfl
      have hnum_q : numAlphabets q = N - 1 := by
        rw [numAlphabets_def] at hnum ⊢
        rw [hq_fin, Finset.card_erase_of_mem (List.mem_toFinset.mpr List.mem_cons_self), hnum]
      have hunsort_q : ¬ IsSorted (phiAbaIter ((N - 1) - 1) (q ++ List.replicate m p₁)) := by
        intro hsort
        apply hunsort
        rw [show N - 1 = ((N - 1) - 1) + 1 by omega, phiAbaIter_succ, hphi_r]
        exact hsort
      obtain ⟨hq_dbl, hv_nd⟩ :=
        (tail_unsorted_iff_double (by omega) hm hnum_q (le_of_eq hq_len) hp₁_not_q).mp hunsort_q
      let v := q.take (N - 1)
      have hv_len : v.length = N - 1 := by
        rw [List.length_take_of_le (by omega)]
      let cs := ss.map List.length
      have hcs_mem : cs ∈ boundedCompFinset m (N - 1) (2 * (N - 1)) := by
        rw [mem_boundedCompFinset_iff]
        have hcs_sum : cs.sum = 2 * (N - 1) := by
          have hl : ss.flatten.length = cs.sum := List.length_flatten
          have hlq : q.length = ss.flatten.length := by
            simp only [q, List.length_flatten, List.map_map]
            have hfn : (List.length ∘ rev : List ℕ → ℕ) = List.length := by
              funext t
              exact length_rev t
            rw [hfn]
          omega
        refine ⟨by simp [cs, hss_len], hcs_sum, ?_⟩
        intro d hd
        rcases List.mem_map.mp hd with ⟨s, hs, rfl⟩
        exact hss_len_bd s hs
      have hsplit_vv : (splitChunks (v ++ v) cs).map rev = ss := by
        have hlen_rev : (ss.map rev).map List.length = cs := by
          simp only [cs, List.map_map]
          have hfn : (List.length ∘ rev : List ℕ → ℕ) = List.length := by
            funext t
            exact length_rev t
          rw [hfn]
        have hsp : splitChunks (v ++ v) cs = ss.map rev := by
          rw [← hq_dbl, ← hlen_rev]
          exact splitChunks_flatten (ss.map rev)
        rw [hsp, List.map_map]
        have hid : (rev ∘ rev : List ℕ → List ℕ) = id := by
          funext t
          exact rev_rev t
        simp [hid]
      let b := List.range' 1 (N - 1)
      have hrb_len : (rev b).length = N - 1 := by
        simp [b]
      have h0_not_rb : 0 ∉ rev b := by
        simp [b, rev_def]
      have hrb_nd : (rev b).Nodup := List.nodup_reverse.mpr List.nodup_range'
      let f : ℕ → ℕ := fun x ↦
        if x = p₁ then 0
        else if h : v.idxOf x < (rev b).length then (rev b)[v.idxOf x] else 0
      have hfp₁ : f p₁ = 0 := by simp [f]
      have hp₁_not_v : p₁ ∉ v := fun h ↦ hp₁_not_q (hq_dbl ▸ List.mem_append_left _ h)
      have hmap_v : v.map f = rev b := by
        refine List.ext_getElem (by simp [hv_len, hrb_len]) fun i hi1 hi2 ↦ ?_
        have hiv : i < v.length := by simpa using hi1
        have hvi_ne : v[i] ≠ p₁ := fun h ↦ hp₁_not_v (h ▸ List.getElem_mem hiv)
        have hidx : v.idxOf v[i] = i := List.Nodup.idxOf_getElem hv_nd i hiv
        simp only [List.getElem_map, f, hvi_ne, ↓reduceIte, hidx, hi2, ↓reduceDIte]
      have hf_injOn : Set.InjOn f { x | x ∈ p₁ :: xs } := by
        intro x hx y hy hxy
        have hmem_case : ∀ z ∈ p₁ :: xs, z = p₁ ∨ z ∈ v := by
          intro z hz
          by_cases hzp : z = p₁
          · exact Or.inl hzp
          · right
            have hzq : z ∈ q := by
              have h := Finset.mem_erase.mpr ⟨hzp, List.mem_toFinset.mpr hz⟩
              rw [← hq_fin, List.mem_toFinset] at h
              exact h
            rw [hq_dbl, List.mem_append, or_self] at hzq
            exact hzq
        rcases hmem_case x hx with hxp | hxv
        · rcases hmem_case y hy with hyp | hyv
          · exact hxp.trans hyp.symm
          · exfalso
            have hy_ne : y ≠ p₁ := fun h ↦ hp₁_not_v (h ▸ hyv)
            have hylt : v.idxOf y < (rev b).length := by
              rw [hrb_len, ← hv_len]
              exact List.idxOf_lt_length_of_mem hyv
            simp only [f, hxp, hy_ne, ↓reduceIte, hylt, ↓reduceDIte] at hxy
            exact h0_not_rb (hxy ▸ List.getElem_mem hylt)
        · rcases hmem_case y hy with hyp | hyv
          · exfalso
            have hx_ne : x ≠ p₁ := fun h ↦ hp₁_not_v (h ▸ hxv)
            have hxlt : v.idxOf x < (rev b).length := by
              rw [hrb_len, ← hv_len]
              exact List.idxOf_lt_length_of_mem hxv
            simp only [f, hyp, hx_ne, ↓reduceIte, hxlt, ↓reduceDIte] at hxy
            exact h0_not_rb (hxy.symm ▸ List.getElem_mem hxlt)
          · have hx_ne : x ≠ p₁ := fun h ↦ hp₁_not_v (h ▸ hxv)
            have hy_ne : y ≠ p₁ := fun h ↦ hp₁_not_v (h ▸ hyv)
            have hxlt : v.idxOf x < (rev b).length := by
              rw [hrb_len, ← hv_len]
              exact List.idxOf_lt_length_of_mem hxv
            have hylt : v.idxOf y < (rev b).length := by
              rw [hrb_len, ← hv_len]
              exact List.idxOf_lt_length_of_mem hyv
            simp only [f, hx_ne, hy_ne, ↓reduceIte, hxlt, hylt, ↓reduceDIte] at hxy
            have hidx_eq : v.idxOf x = v.idxOf y := by
              have hinj := List.nodup_iff_injective_getElem.mp hrb_nd
              exact Fin.ext_iff.mp
                (@hinj ⟨v.idxOf x, hxlt⟩ ⟨v.idxOf y, hylt⟩ hxy)
            have hx_v : v.idxOf x < v.length := List.idxOf_lt_length_of_mem hxv
            have hy_v : v.idxOf y < v.length := List.idxOf_lt_length_of_mem hyv
            have h1 := List.getElem_idxOf hx_v
            have h2 := List.getElem_idxOf hy_v
            rw [← h1, ← h2]
            simp [hidx_eq]
      have hmap_r : (p₁ :: xs).map f = word36Raw N cs := by
        rw [hr_join, ← hsplit_vv, joinWithSep_map, hfp₁]
        unfold word36Raw
        congr 1
        have hvv_map : (v ++ v).map f = rev b ++ rev b := by
          simp [hmap_v]
        rw [← hvv_map, splitChunks_map, List.map_map, List.map_map]
        refine List.map_congr_left fun t _ ↦ ?_
        simp [Function.comp_apply, rev_def, List.map_reverse]
      simp only [lemma36RGWFinset, Finset.mem_image]
      refine ⟨cs, hcs_mem, ?_⟩
      unfold word36
      rw [← hmap_r, toRGW_map_injOn hf_injOn, hrgw]

/-- **Lemma 3.6** (`proofs.tex`, lines 64–67):
For fixed $N \ge 3$ and $m \ge 1$ over an infinite alphabet `A`, the number of inequivalent set
partitions `p` satisfying $N(p) = N$, $|\mathrm{ind}_p(p_1)| = m$,
$|p| = 2(N(p)-1) + |\mathrm{ind}_p(p_1)|$, and $\phi_{aba}^{N(p)-1}(p)$ unsorted is
$\binom{2N+m-3}{m-1} - m\binom{N+m-3}{m-1}$. -/
theorem lemma_3_6 [DecidableEq A] [Infinite A] {N m : ℕ} (hN : 3 ≤ N) (hm : 1 ≤ m) :
    Nat.card { q : Quotient (wordEquivSetoid A) //
      OnWordClass (IsLemma36Word (A := A) N m) isLemma36Word_of_wordEquiv q } =
        (2 * N + m - 3).choose (m - 1) - m * (N + m - 3).choose (m - 1) := by
  rw [natCard_quotient_eq_finset_rgw (IsLemma36Word (A := A) N m) isLemma36Word_of_wordEquiv
    (IsLemma36Word (A := ℕ) N m)
    (fun r ↦ isLemma36Word_map_injective (Infinite.natEmbedding A).injective N m r)
    (lemma36RGWFinset N m) (mem_lemma36RGWFinset_iff hN hm)]
  exact card_lemma36RGWFinset hN hm

end ChunkSplittingAndLemma36

end Papers.arxiv_2403_05113
