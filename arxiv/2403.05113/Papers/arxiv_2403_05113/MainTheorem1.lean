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

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Papers.arxiv_2403_05113.ClumpingAndTrunc

/-!
# Proof of Theorem 1.1 and Unified Tail-Unsorted Characterization

This module formalizes Xia's Theorem 3.2 sharpness bound (`introduction.tex`, line 164), the
five-segment inductive invariant `five_segment_unsorted_eq`, the unified tail-unsorted
characterization `tail_unsorted_iff_double` valid for all $k \ge 2$, and **Theorem 1.1**
(`theorem_1_1`, `introduction.tex`, lines 166–168 and `proofs.tex`, lines 8–14):

* `not_isSorted_phiAbaIter_wordPow_two`: for any duplicate-free list `as` of length $N \ge 3$,
  $(a_1 \cdots a_N)^2$ is not sorted after applying $\phi_{aba}^{N-1}$.
* `tail_unsorted_iff_double`: for any $k \ge 2$, `q` with $N(q) = k$ and $|q| \le 2k$, $x \notin q$,
  and $\ell \ge 1$, $\phi_{aba}^{k-1}(q x^\ell)$ is unsorted iff $q = (q_1 \cdots q_k)^2$ with
  distinct $q_1, \dots, q_k$.
* **Theorem 1.1** (`theorem_1_1`): if $|p| \le 2N(p)$ for some $N(p) \ge 3$ and
  `p` is not sorted after applying $\phi_{aba}^{N(p)-1}$, then `p` is equivalent to
  $(a_1 a_2 \cdots a_{N(p)})^2$.
-/

@[expose] public section

namespace Papers.arxiv_2403_05113

section MultiplicityAndSortedBlockHelpers

variable {A : Type*} [DecidableEq A]

/-- Sum of alphabet multiplicities over `p.toFinset` equals `p.length`. -/
theorem sum_count_toFinset (p : List A) :
    ∑ a ∈ p.toFinset, p.count a = p.length := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    simp only [List.toFinset_cons, List.length_cons]
    by_cases hx : x ∈ xs
    · have hmem : x ∈ xs.toFinset := List.mem_toFinset.mpr hx
      rw [Finset.insert_eq_of_mem hmem, ← Finset.add_sum_erase _ _ hmem]
      have hrest :
          ∑ a ∈ xs.toFinset.erase x, (x :: xs).count a =
            ∑ a ∈ xs.toFinset.erase x, xs.count a := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hax : a ≠ x := (Finset.mem_erase.mp ha).1
        simp [List.count_cons, beq_false_of_ne hax.symm]
      rw [hrest, List.count_cons_self]
      have hsum_xs := Finset.add_sum_erase xs.toFinset (fun a ↦ xs.count a) hmem
      omega
    · have hnot : x ∉ xs.toFinset := by simpa using hx
      rw [Finset.sum_insert hnot, List.count_cons_self, List.count_eq_zero_of_not_mem hx,
        Nat.zero_add]
      have hrest :
          ∑ a ∈ xs.toFinset, (x :: xs).count a = ∑ a ∈ xs.toFinset, xs.count a := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hax : x ≠ a := fun h ↦ hnot (h ▸ ha)
        simp [List.count_cons, beq_false_of_ne hax]
      rw [hrest, ih]
      omega

/-- Any non-clumped alphabet in `p` has multiplicity at least `2`. -/
theorem count_ge_two_of_not_isClumped {p : List A} {a : A} (h : ¬ IsClumped p a) :
    2 ≤ p.count a := by
  by_contra hlt
  exact h (isClumped_of_count_le_one (by omega))

/-- If $C(p) = 0$ and $|p| \le 2N(p)$, then $|p| = 2N(p)$ and every $a \in p$ has count `2`. -/
theorem count_eq_two_of_clumpedCount_zero {p : List A}
    (hcl : clumpedCount p = 0) (hlen : p.length ≤ 2 * numAlphabets p) :
    p.length = 2 * numAlphabets p ∧ ∀ a ∈ p, p.count a = 2 := by
  have hge2 : ∀ a ∈ p.toFinset, 2 ≤ p.count a := by
    intro a ha
    apply count_ge_two_of_not_isClumped
    intro hca
    have hpos : 0 < clumpedCount p :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hca⟩⟩
    omega
  have hlow : 2 * numAlphabets p ≤ ∑ a ∈ p.toFinset, p.count a := by
    calc 2 * numAlphabets p
        = p.toFinset.card * 2 := by rw [numAlphabets_def, Nat.mul_comm]
      _ = ∑ _a ∈ p.toFinset, 2 := by simp
      _ ≤ ∑ a ∈ p.toFinset, p.count a := Finset.sum_le_sum hge2
  rw [sum_count_toFinset] at hlow
  have heq_len : p.length = 2 * numAlphabets p := le_antisymm hlen hlow
  refine ⟨heq_len, fun a ha ↦ ?_⟩
  have hsum_eq : ∑ x ∈ p.toFinset, 2 = ∑ x ∈ p.toFinset, p.count x := by
    rw [sum_count_toFinset, heq_len]
    simp [numAlphabets_def, Nat.mul_comm]
  exact ((Finset.sum_eq_sum_iff_of_le hge2).mp hsum_eq a (List.mem_toFinset.mpr ha)).symm

/-- Decomposes `p = a :: rest` with `p.count a = 2` as `[a] ++ s₁ ++ [a] ++ s₂`. -/
theorem split_two_occ_cons {a : A} {rest : List A} (hc : (a :: rest).count a = 2) :
    ∃ s₁ s₂ : List A, a ∉ s₁ ∧ a ∉ s₂ ∧ a :: rest = [a] ++ s₁ ++ [a] ++ s₂ := by
  have hc_rest : rest.count a = 1 := by
    rw [List.count_cons_self] at hc
    omega
  have ha_rest : a ∈ rest := List.count_pos_iff.mp (by omega)
  obtain ⟨s₁, s₂, hs₁, rfl⟩ := exists_first_split_of_mem ha_rest
  have hs₂_cnt : s₂.count a = 0 := by
    simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
      List.count_eq_zero_of_not_mem hs₁, Nat.zero_add] at hc_rest
    omega
  have hs₂ : a ∉ s₂ := List.count_eq_zero.mp hs₂_cnt
  exact ⟨s₁, s₂, hs₁, hs₂, by simp [List.append_assoc]⟩

/-- Counts occurrences of `c ≠ b` across `[b] ++ s₁ ++ [b] ++ s₂`. -/
theorem count_two_occ_split {p s₁ s₂ : List A} {b c : A}
    (hp : p = [b] ++ s₁ ++ [b] ++ s₂) (hcb : c ≠ b) :
    p.count c = s₁.count c + s₂.count c := by
  subst hp
  simp [List.count_append, hcb.symm]

@[simp]
theorem toFinset_rev (u : List A) : (rev u).toFinset = u.toFinset := by
  ext x
  simp [rev_def]

omit [DecidableEq A] in
theorem isClumped_of_append_left {u v : List A} {a : A} (h : IsClumped (u ++ v) a) :
    IsClumped u a := by
  intro i j r hij hjk hi hr
  have hlt : ∀ m : Fin u.length, m.1 < (u ++ v).length := fun m ↦ by
    have hm := m.2
    simp only [List.length_append]
    omega
  have hget : ∀ m : Fin u.length, (u ++ v)[m.1]'(hlt m) = u[m.1] := fun m ↦
    List.getElem_append_left m.2
  exact (hget j).symm.trans (h ⟨i.1, hlt i⟩ ⟨j.1, hlt j⟩ ⟨r.1, hlt r⟩
    hij hjk ((hget i).trans hi) ((hget r).trans hr))

omit [DecidableEq A] in
theorem isClumped_of_append_right {u v : List A} {a : A} (h : IsClumped (u ++ v) a) :
    IsClumped v a := by
  intro i j r hij hjk hi hr
  have hlt : ∀ m : Fin v.length, u.length + m.1 < (u ++ v).length := fun m ↦ by
    simp [m.2]
  have hget : ∀ m : Fin v.length, (u ++ v)[u.length + m.1]'(hlt m) = v[m.1] := fun m ↦ by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp
  exact (hget j).symm.trans (h ⟨u.length + i.1, hlt i⟩ ⟨u.length + j.1, hlt j⟩
    ⟨u.length + r.1, hlt r⟩ (Nat.add_lt_add_left hij _) (Nat.add_lt_add_left hjk _)
    ((hget i).trans hi) ((hget r).trans hr))

omit [DecidableEq A] in
/-- If `a` appears in `u` and in `v`, and a letter `c ≠ a` appears in `m`, then `a` is not clumped
in `u ++ m ++ v`. -/
theorem not_isClumped_of_mem_sep {u m v : List A} {a c : A}
    (hu : a ∈ u) (hv : a ∈ v) (hm : c ∈ m) (hca : c ≠ a) :
    ¬ IsClumped (u ++ m ++ v) a := by
  intro hcl
  obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem hu
  obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem hm
  obtain ⟨i₃, hi₃, hget₃⟩ := List.getElem_of_mem hv
  let w := u ++ m ++ v
  have hlen_w : w.length = u.length + m.length + v.length := by
    simp [w, Nat.add_assoc]
  let idx₁ : Fin w.length := ⟨i₁, by omega⟩
  let idx₂ : Fin w.length := ⟨u.length + i₂, by omega⟩
  let idx₃ : Fin w.length := ⟨u.length + m.length + i₃, by omega⟩
  have h12 : idx₁ < idx₂ := by
    change i₁ < u.length + i₂
    omega
  have h23 : idx₂ < idx₃ := by
    change u.length + i₂ < u.length + m.length + i₃
    omega
  have hv₁ : w[idx₁.1] = a := by
    have hlt1 : i₁ < (u ++ m).length := by
      simp only [List.length_append]
      omega
    change (u ++ m ++ v)[i₁]'_ = a
    rw [List.getElem_append_left hlt1, List.getElem_append_left hi₁]
    exact hget₁
  have hv₃ : w[idx₃.1] = a := by
    have hge1 : (u ++ m).length ≤ u.length + m.length + i₃ := by
      simp only [List.length_append]
      omega
    change (u ++ m ++ v)[u.length + m.length + i₃]'_ = a
    rw [List.getElem_append_right hge1]
    have hsub : u.length + m.length + i₃ - (u.length + m.length) = i₃ := by omega
    simpa [List.length_append, hsub] using hget₃
  have hv₂ : w[idx₂.1] = c := by
    have hlt1 : u.length + i₂ < (u ++ m).length := by
      simp [hi₂]
    have hge1 : u.length ≤ u.length + i₂ := Nat.le_add_right _ _
    change (u ++ m ++ v)[u.length + i₂]'_ = c
    rw [List.getElem_append_left hlt1, List.getElem_append_right hge1]
    simpa using hget₂
  exact hca (hv₂.symm.trans (hcl idx₁ idx₂ idx₃ h12 h23 hv₁ hv₃))

omit [DecidableEq A] in
/-- If `a` is clumped in `mid` and absent from `pre` and `post`, then `a` is clumped in
`pre ++ mid ++ post`. -/
theorem isClumped_append_around_of_not_mem {pre mid post : List A} {a : A}
    (hpre : a ∉ pre) (hpost : a ∉ post) (hmid : IsClumped mid a) :
    IsClumped (pre ++ mid ++ post) a := by
  classical
  obtain ⟨u, v, k, hau, hav, rfl⟩ := isClumped_iff_exists_replicate.mp hmid
  rw [isClumped_iff_exists_replicate]
  refine ⟨pre ++ u, v ++ post, k, by simp [hpre, hau], by simp [hav, hpost], ?_⟩
  simp [List.append_assoc]

omit [DecidableEq A] in
/-- Prepending a fresh contiguous run `List.replicate k d` to a sorted word preserves `IsSorted`. -/
theorem isSorted_replicate_append_of_not_mem {Q : List A} {d : A} (k : ℕ)
    (hd : d ∉ Q) (hQ : IsSorted Q) :
    IsSorted (List.replicate k d ++ Q) := by
  classical
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hxd | hxQ
  · have heq : x = d := List.eq_of_mem_replicate hxd
    subst heq
    rw [isClumped_iff_exists_replicate]
    exact ⟨[], Q, k, by simp, hd, rfl⟩
  · have hxd : x ≠ d := fun h ↦ hd (h ▸ hxQ)
    have hnot : x ∉ List.replicate k d := fun h ↦ hxd (List.eq_of_mem_replicate h)
    have h := isClumped_append_around_of_not_mem
      (pre := List.replicate k d) (post := ([] : List A)) hnot (by simp) (hQ x hxQ)
    simpa using h

omit [DecidableEq A] in
/-- Every homogeneous block `List.replicate k d` is sorted. -/
theorem isSorted_replicate (k : ℕ) (d : A) : IsSorted (List.replicate k d) := by
  simpa using isSorted_replicate_append_of_not_mem k (by simp) (isSorted_nil (A := A))

omit [DecidableEq A] in
/-- `IsSorted` is invariant under `WordEquiv`. -/
theorem isSorted_iff_of_wordEquiv {p q : List A} (h : WordEquiv p q) :
    IsSorted p ↔ IsSorted q := by
  classical
  rcases h with ⟨f, rfl⟩
  rw [isSorted_iff_clumpedCount_eq_numAlphabets, isSorted_iff_clumpedCount_eq_numAlphabets,
    clumpedCount_map_injective f.injective, numAlphabets_map_injective f.injective]

/-- Peeling a sorted prefix `P` disjoint from `Z`:
$\phi_{aba}(P ++ Z) = \phi_{aba}(Z) ++ \phi_{aba}(P)$. -/
theorem phiAba_sorted_append_disjoint {P Z : List A} (hP : IsSorted P)
    (hdisj : ∀ x ∈ P, x ∉ Z) :
    phiAba (P ++ Z) = phiAba Z ++ phiAba P := by
  induction hlen : P.length using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    cases P with
    | nil => simp
    | cons a rest =>
      obtain ⟨u, v, k, hau, hav, heq⟩ :=
        isClumped_iff_exists_replicate.mp (hP a List.mem_cons_self)
      cases u with
      | nil =>
        simp only [List.nil_append] at heq
        have hk_pos : 0 < k := by
          cases k with
          | zero =>
            simp only [List.replicate_zero, List.nil_append] at heq
            exact absurd (heq ▸ List.mem_cons_self) hav
          | succ m => exact Nat.succ_pos m
        have hlen_v : v.length < n := by
          have hl := congrArg List.length heq
          simp only [List.length_cons, List.length_append, List.length_replicate] at hl hlen
          omega
        have hP_v : IsSorted v := fun x hx ↦
          isClumped_of_append_right (heq ▸ hP x (heq ▸ List.mem_append_right _ hx))
        have hdisj_v : ∀ x ∈ v, x ∉ Z := fun x hx ↦ hdisj x (heq ▸ List.mem_append_right _ hx)
        have ha_Z : a ∉ Z := hdisj a List.mem_cons_self
        have ha_vZ : a ∉ v ++ Z := by
          rw [List.mem_append, not_or]
          exact ⟨hav, ha_Z⟩
        rw [heq, List.append_assoc, phiAba_replicate_append k ha_vZ,
          phiAba_replicate_append k hav, ih v.length hlen_v hP_v hdisj_v rfl, List.append_assoc]
      | cons u0 us =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact absurd (heq.1 ▸ List.mem_cons_self) hau

/-- For a duplicate-free prefix `s` disjoint from `Q`,
$\phi_{aba}(s ++ Q) = \phi_{aba}(Q) ++ \mathrm{r}(s)$. -/
theorem phiAba_nodup_append_disjoint {s Q : List A} (hs : s.Nodup)
    (hdisj : ∀ x ∈ s, x ∉ Q) :
    phiAba (s ++ Q) = phiAba Q ++ rev s := by
  induction s with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hs
    have ha_Q : a ∉ Q := hdisj a List.mem_cons_self
    have ha_xsQ : a ∉ xs ++ Q := by
      rw [List.mem_append, not_or]
      exact ⟨hs.1, ha_Q⟩
    have hdisj_xs : ∀ x ∈ xs, x ∉ Q := fun x hx ↦ hdisj x (List.mem_cons_of_mem a hx)
    have hcons : (a :: xs) ++ Q = List.replicate 1 a ++ (xs ++ Q) := rfl
    rw [rev_cons, hcons, phiAba_replicate_append 1 ha_xsQ, ih hs.2 hdisj_xs, List.append_assoc]
    rfl

end MultiplicityAndSortedBlockHelpers

section XiaSharpnessAndInvariant

variable {A : Type*} [DecidableEq A]

/-- **Xia's Theorem 3.2 (Sharpness)** (`introduction.tex`, line 164):
For any duplicate-free list `as` of length $N \ge 3$, the word $(a_1 a_2 \cdots a_N)^2$ is not
sorted after applying $\phi_{aba}^{N-1}$. -/
theorem not_isSorted_phiAbaIter_wordPow_two {as : List A}
    (hnodup : as.Nodup) (hN : 3 ≤ as.length) :
    ¬ IsSorted (phiAbaIter (as.length - 1) (wordPow as 2)) := by
  induction hk : as.length generalizing as with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 2
    · subst hk2
      rcases as with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩
      · simp at hk
      · simp at hk
      · simp at hk
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true] at hnodup
        rcases hnodup with ⟨⟨h12, h13⟩, h23, -⟩
        have hp1 : wordPow [a₁, a₂, a₃] 2 = [a₁] ++ [a₂, a₃] ++ [a₁] ++ [a₂, a₃] := rfl
        have hstep1 : phiAba (wordPow [a₁, a₂, a₃] 2) = [a₃, a₂, a₃, a₂, a₁, a₁] := by
          rw [hp1, phiAba_two_occ (by simp [h12, h13]) (by simp [h12, h13])]
          have hnd : ([a₂, a₃] : List A).Nodup := by simp [h23]
          rw [phiAba_nodup hnd]
          rfl
        have hstep2 : phiAba [a₃, a₂, a₃, a₂, a₁, a₁] = [a₂, a₁, a₁, a₂, a₃, a₃] := by
          have hp2 : [a₃, a₂, a₃, a₂, a₁, a₁] =
              [a₃] ++ [a₂] ++ [a₃] ++ ([a₂] ++ List.replicate 2 a₁) := rfl
          rw [hp2, phiAba_two_occ (by simp [Ne.symm h23]) (by simp [Ne.symm h23, Ne.symm h13])]
          have hnd2 : ([a₂] : List A).Nodup := by simp
          rw [phiAba_nodup hnd2, phiAba_nodup_append_replicate hnd2 (by simp [h12]) 2]
          rfl
        intro hsort
        have hiter : phiAbaIter 2 (wordPow [a₁, a₂, a₃] 2) = [a₂, a₁, a₁, a₂, a₃, a₃] := by
          rw [phiAbaIter_succ, phiAbaIter_one, hstep1, hstep2]
        rw [Nat.add_sub_cancel, hiter] at hsort
        have hcl2 : IsClumped ([a₂] ++ [a₁, a₁] ++ [a₂, a₃, a₃]) a₂ :=
          hsort a₂ List.mem_cons_self
        exact not_isClumped_of_mem_sep (u := [a₂]) (m := [a₁, a₁]) (v := [a₂, a₃, a₃])
          List.mem_cons_self List.mem_cons_self List.mem_cons_self h12 hcl2
      · simp at hk
    · have hk_ge3 : 3 ≤ k := by omega
      cases as with
      | nil => simp at hk
      | cons a bs =>
        rw [List.nodup_cons] at hnodup
        have hbs_len : bs.length = k := Nat.succ.inj hk
        have hstep1 : phiAba (wordPow (a :: bs) 2) =
            wordPow (rev bs) 2 ++ List.replicate 2 a := by
          have hp1 : wordPow (a :: bs) 2 = [a] ++ bs ++ [a] ++ bs := by
            simp [wordPow_two, List.append_assoc]
          rw [hp1, phiAba_two_occ hnodup.1 hnodup.1, phiAba_nodup hnodup.2]
          simp [wordPow_two]
        have ha_not : a ∉ wordPow (rev bs) 2 := by
          simp [wordPow_two, rev_def, hnodup.1]
        have hcl_a : IsClumped (wordPow (rev bs) 2 ++ List.replicate 2 a) a := by
          rw [isClumped_iff_exists_replicate]
          exact ⟨wordPow (rev bs) 2, [], 2, ha_not, by simp, by simp⟩
        intro hsort
        have hsort' :
            IsSorted (phiAbaIter (k - 1) (wordPow (rev bs) 2 ++ List.replicate 2 a)) := by
          have hk_eq : k + 1 - 1 = (k - 1) + 1 := by omega
          rw [hk_eq, phiAbaIter_succ, hstep1] at hsort
          exact hsort
        have hfilt_sorted :
            IsSorted ((phiAbaIter (k - 1)
              (wordPow (rev bs) 2 ++ List.replicate 2 a)).filter (· ≠ a)) :=
          hsort'.filter _
        rw [filter_ne_phiAbaIter_of_isClumped (k - 1) hcl_a] at hfilt_sorted
        have hfilt_eq :
            (wordPow (rev bs) 2 ++ List.replicate 2 a).filter (· ≠ a) = wordPow (rev bs) 2 := by
          have h1 : (wordPow (rev bs) 2).filter (· ≠ a) = wordPow (rev bs) 2 := by
            rw [List.filter_eq_self]
            intro y hy
            exact decide_eq_true (fun h : y = a ↦ ha_not (h ▸ hy))
          have h2 : (List.replicate 2 a).filter (· ≠ a) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy
            simp [List.eq_of_mem_replicate hy]
          rw [List.filter_append, h1, h2, List.append_nil]
        rw [hfilt_eq] at hfilt_sorted
        have hrev_nd : (rev bs).Nodup := by simpa [rev_def] using List.nodup_reverse.mpr hnodup.2
        have hrev_len : (rev bs).length = k := by simp [hbs_len]
        exact ih hrev_nd (by omega) hrev_len hfilt_sorted

/-- Five-segment inductive invariant: in `W = P ++ L₁ ++ M ++ L₂ ++ S`, where `P, M, S` are
pairwise-disjoint sorted segments (`M ≠ []`, `S ≠ []`) disjoint from the duplicate-free permutations
`L₁, L₂` of length `r ≥ 1`, if `phiAbaIter (r - 1) W` is unsorted then `L₁ = L₂`. -/
theorem five_segment_unsorted_eq :
    ∀ (r : ℕ) (P L₁ M L₂ S : List A),
      1 ≤ r → L₁.Nodup → L₂.Nodup → L₁.length = r → L₁.toFinset = L₂.toFinset →
      IsSorted P → IsSorted M → IsSorted S → M ≠ [] → S ≠ [] →
      Disjoint P.toFinset M.toFinset → Disjoint P.toFinset S.toFinset →
      Disjoint M.toFinset S.toFinset →
      Disjoint P.toFinset L₁.toFinset → Disjoint M.toFinset L₁.toFinset →
      Disjoint S.toFinset L₁.toFinset →
      ¬ IsSorted (phiAbaIter (r - 1) (P ++ L₁ ++ M ++ L₂ ++ S)) →
      L₁ = L₂
  | 0, _, _, _, _, _, hr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, _, L₁, _, L₂, _, _, hnd₁, hnd₂, hlen₁, hfin, _, _, _, _, _, _, _, _, _, _, _, _ => by
    have hlen₂ : L₂.length = 1 := by
      rw [← List.toFinset_card_of_nodup hnd₂, ← hfin, List.toFinset_card_of_nodup hnd₁, hlen₁]
    rcases L₁ with _ | ⟨a, _ | _⟩
    · simp at hlen₁
    · rcases L₂ with _ | ⟨b, _ | _⟩
      · simp at hlen₂
      · have hab : a = b := by simpa using hfin
        subst hab
        rfl
      · simp at hlen₂
    · simp at hlen₁
  | r' + 2, P, L₁, M, L₂, S, _, hnd₁, hnd₂, hlen₁, hfin, hP, hM, hS, hM_ne, hS_ne,
      hdPM, hdPS, hdMS, hdPL₁, hdML₁, hdSL₁, hunsort => by
    let r := r' + 2
    let W := P ++ L₁ ++ M ++ L₂ ++ S
    let PMS := P.toFinset ∪ M.toFinset ∪ S.toFinset
    have hdPMS_L₁ : Disjoint PMS L₁.toFinset := by
      simp only [PMS, Finset.disjoint_union_left]
      exact ⟨⟨hdPL₁, hdML₁⟩, hdSL₁⟩
    have hW_fin : W.toFinset = PMS ∪ L₁.toFinset := by
      ext x
      simp only [W, PMS, List.toFinset_append, hfin, Finset.mem_union]
      tauto
    have hcard_L₁ : L₁.toFinset.card = r := by
      rw [List.toFinset_card_of_nodup hnd₁, hlen₁]
    have hnum_W : numAlphabets W = PMS.card + r := by
      rw [numAlphabets_def]
      rw [hW_fin, Finset.card_union_of_disjoint hdPMS_L₁, hcard_L₁]
    have hcl_P : ∀ x ∈ P, IsClumped W x := by
      intro x hx
      have hx_rest : x ∉ L₁ ++ M ++ L₂ ++ S := by
        simp only [List.mem_append, not_or]
        have hxP : x ∈ P.toFinset := List.mem_toFinset.mpr hx
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact fun h ↦ Finset.disjoint_left.mp hdPL₁ hxP (List.mem_toFinset.mpr h)
        · exact fun h ↦ Finset.disjoint_left.mp hdPM hxP (List.mem_toFinset.mpr h)
        · exact fun h ↦ Finset.disjoint_left.mp hdPL₁ hxP (hfin ▸ List.mem_toFinset.mpr h)
        · exact fun h ↦ Finset.disjoint_left.mp hdPS hxP (List.mem_toFinset.mpr h)
      have h := isClumped_append_around_of_not_mem (pre := ([] : List A))
        (post := L₁ ++ M ++ L₂ ++ S) (by simp) hx_rest (hP x hx)
      simpa [W, List.append_assoc] using h
    have hcl_M : ∀ x ∈ M, IsClumped W x := by
      intro x hx
      have hxM : x ∈ M.toFinset := List.mem_toFinset.mpr hx
      have hx_pre : x ∉ P ++ L₁ := by
        rw [List.mem_append, not_or]
        exact ⟨fun h ↦ Finset.disjoint_right.mp hdPM hxM (List.mem_toFinset.mpr h),
          fun h ↦ Finset.disjoint_left.mp hdML₁ hxM (List.mem_toFinset.mpr h)⟩
      have hx_post : x ∉ L₂ ++ S := by
        rw [List.mem_append, not_or]
        exact ⟨fun h ↦ Finset.disjoint_left.mp hdML₁ hxM (hfin ▸ List.mem_toFinset.mpr h),
          fun h ↦ Finset.disjoint_left.mp hdMS hxM (List.mem_toFinset.mpr h)⟩
      have h := isClumped_append_around_of_not_mem hx_pre hx_post (hM x hx)
      simpa [W, List.append_assoc] using h
    have hcl_S : ∀ x ∈ S, IsClumped W x := by
      intro x hx
      have hxS : x ∈ S.toFinset := List.mem_toFinset.mpr hx
      have hx_pre : x ∉ P ++ L₁ ++ M ++ L₂ := by
        simp only [List.mem_append, not_or]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact fun h ↦ Finset.disjoint_right.mp hdPS hxS (List.mem_toFinset.mpr h)
        · exact fun h ↦ Finset.disjoint_left.mp hdSL₁ hxS (List.mem_toFinset.mpr h)
        · exact fun h ↦ Finset.disjoint_right.mp hdMS hxS (List.mem_toFinset.mpr h)
        · exact fun h ↦ Finset.disjoint_left.mp hdSL₁ hxS (hfin ▸ List.mem_toFinset.mpr h)
      have h := isClumped_append_around_of_not_mem
        (post := ([] : List A)) hx_pre (by simp) (hS x hx)
      simpa [W, List.append_assoc] using h
    have hnot_cl_L₁ : ∀ x ∈ L₁, ¬ IsClumped W x := by
      intro x hx
      have hx₂ : x ∈ L₂ := List.mem_toFinset.mp (hfin ▸ List.mem_toFinset.mpr hx)
      cases hM_case : M with
      | nil => exact absurd hM_case hM_ne
      | cons m₀ ms =>
        have hm₀ : m₀ ∈ M := hM_case ▸ List.mem_cons_self
        have hm₀x : m₀ ≠ x := fun h ↦
          Finset.disjoint_left.mp hdML₁ (List.mem_toFinset.mpr hm₀)
            (List.mem_toFinset.mpr (h ▸ hx))
        have hW_assoc : W = (P ++ L₁) ++ M ++ (L₂ ++ S) := by simp [W, List.append_assoc]
        rw [hW_assoc]
        exact not_isClumped_of_mem_sep (List.mem_append_right P hx)
          (List.mem_append_left S hx₂) hm₀ hm₀x
    have hcl_W_set : W.toFinset.filter (fun x ↦ IsClumped W x) = PMS := by
      ext x
      simp only [Finset.mem_filter, hW_fin, Finset.mem_union]
      refine ⟨?_, ?_⟩
      · rintro ⟨hxPMS | hxL₁, hclx⟩
        · exact hxPMS
        · exact absurd hclx (hnot_cl_L₁ x (List.mem_toFinset.mp hxL₁))
      · intro hxPMS
        refine ⟨Or.inl hxPMS, ?_⟩
        simp only [PMS, Finset.mem_union, List.mem_toFinset] at hxPMS
        rcases hxPMS with (hxP | hxM) | hxS
        · exact hcl_P x hxP
        · exact hcl_M x hxM
        · exact hcl_S x hxS
    have hC_W : clumpedCount W = PMS.card := by
      rw [clumpedCount_def]
      rw [hcl_W_set]
    have hnot_sort_j : ∀ j ≤ r' + 1, ¬ IsSorted (phiAbaIter j W) := by
      intro j hj hsort
      have hrem : (r' + 2) - 1 = (r' + 1 - j) + j := by omega
      rw [hrem, phiAbaIter_add] at hunsort
      exact hunsort (hsort.phiAbaIter _)
    have hC_phiW : clumpedCount (phiAba W) = PMS.card + 1 := by
      have hlow1 : clumpedCount W < clumpedCount (phiAba W) :=
        corollary_2_2 (hnot_sort_j 0 (Nat.zero_le _))
      have hgap : ∀ d ≤ r',
          clumpedCount (phiAba W) + d ≤ clumpedCount (phiAbaIter (d + 1) W) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ihd =>
          have h1 := ihd (by omega)
          have h2 := corollary_2_2 (hnot_sort_j (d + 1) (by omega))
          rw [phiAbaIter_succ']
          omega
      have hstep := hgap r' (le_refl _)
      have hle_num := clumpedCount_le_numAlphabets (phiAbaIter (r' + 1) W)
      rw [numAlphabets_phiAbaIter, hnum_W] at hle_num
      have hne_num : clumpedCount (phiAbaIter (r' + 1) W) ≠ PMS.card + r := by
        intro heq
        apply hnot_sort_j (r' + 1) (le_refl _)
        rw [isSorted_iff_clumpedCount_eq_numAlphabets, numAlphabets_phiAbaIter, hnum_W]
        exact heq
      omega
    have hP_disj_Z : ∀ x ∈ P, x ∉ L₁ ++ M ++ L₂ ++ S := by
      intro x hx
      have hxP : x ∈ P.toFinset := List.mem_toFinset.mpr hx
      simp only [List.mem_append, not_or]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact fun h ↦ Finset.disjoint_left.mp hdPL₁ hxP (List.mem_toFinset.mpr h)
      · exact fun h ↦ Finset.disjoint_left.mp hdPM hxP (List.mem_toFinset.mpr h)
      · exact fun h ↦ Finset.disjoint_left.mp hdPL₁ hxP (hfin ▸ List.mem_toFinset.mpr h)
      · exact fun h ↦ Finset.disjoint_left.mp hdPS hxP (List.mem_toFinset.mpr h)
    have hW_peelP : phiAba W = phiAba (L₁ ++ M ++ L₂ ++ S) ++ phiAba P := by
      have hW_assoc : W = P ++ (L₁ ++ M ++ L₂ ++ S) := by simp [W, List.append_assoc]
      rw [hW_assoc]
      exact phiAba_sorted_append_disjoint hP hP_disj_Z
    cases L₁ with
    | nil => simp at hlen₁
    | cons d v₁ =>
      rw [List.nodup_cons] at hnd₁
      have hv₁_len : v₁.length = r' + 1 := Nat.succ.inj hlen₁
      have hd_L₁ : d ∈ (d :: v₁).toFinset := List.mem_toFinset.mpr List.mem_cons_self
      have hd_L₂ : d ∈ L₂ := List.mem_toFinset.mp (hfin ▸ hd_L₁)
      obtain ⟨v₂, v₃, hdv₂, hL₂_eq⟩ := exists_first_split_of_mem hd_L₂
      have hnd₂' : (v₂ ++ d :: v₃).Nodup := hL₂_eq ▸ hnd₂
      have hdv₃ : d ∉ v₃ := (List.nodup_cons.mp (List.nodup_append.mp hnd₂').2.1).1
      have hd_not_P : d ∉ P := fun h ↦
        Finset.disjoint_left.mp hdPL₁ (List.mem_toFinset.mpr h) hd_L₁
      have hd_not_M : d ∉ M := fun h ↦
        Finset.disjoint_left.mp hdML₁ (List.mem_toFinset.mpr h) hd_L₁
      have hd_not_S : d ∉ S := fun h ↦
        Finset.disjoint_left.mp hdSL₁ (List.mem_toFinset.mpr h) hd_L₁
      let seg₁ := v₁ ++ M ++ v₂
      let seg₂ := v₃ ++ S
      have hd_seg₁ : d ∉ seg₁ := by simp [seg₁, hnd₁.1, hd_not_M, hdv₂]
      have hd_seg₂ : d ∉ seg₂ := by simp [seg₂, hdv₃, hd_not_S]
      have hZ_split : (d :: v₁) ++ M ++ L₂ ++ S = [d] ++ seg₁ ++ [d] ++ seg₂ := by
        simp [seg₁, seg₂, hL₂_eq, List.append_assoc]
      have hphiW_split : phiAba W = phiAba seg₁ ++ phiAba seg₂ ++ [d, d] ++ phiAba P := by
        rw [hW_peelP, hZ_split, phiAba_two_occ hd_seg₁ hd_seg₂, List.append_assoc]
      have hv₂_nil : v₂ = [] := by
        cases hv₂_case : v₂ with
        | nil => rfl
        | cons e v₂' =>
          exfalso
          have he_L₂ : e ∈ L₂ := by
            rw [hL₂_eq, hv₂_case]
            exact List.mem_append_left _ List.mem_cons_self
          have hed : e ≠ d := fun h ↦ hdv₂ (hv₂_case ▸ (h ▸ List.mem_cons_self))
          have he_L₁ : e ∈ d :: v₁ :=
            List.mem_toFinset.mp (hfin.symm ▸ List.mem_toFinset.mpr he_L₂)
          have he_v₁ : e ∈ v₁ := by
            rcases List.mem_cons.mp he_L₁ with rfl | hmem
            · exact absurd rfl hed
            · exact hmem
          have hseg₁_unsort : ¬ IsSorted seg₁ := by
            intro hsort1
            cases hM_c : M with
            | nil => exact absurd hM_c hM_ne
            | cons m₀ ms =>
              have hm₀ : m₀ ∈ M := hM_c ▸ List.mem_cons_self
              have hm₀e : m₀ ≠ e := fun h ↦
                Finset.disjoint_left.mp hdML₁ (List.mem_toFinset.mpr hm₀)
                  (List.mem_toFinset.mpr (h ▸ List.mem_cons_of_mem d he_v₁))
              have hcl_e : IsClumped (v₁ ++ M ++ (e :: v₂')) e :=
                hv₂_case ▸ hsort1 e (List.mem_append_left _ (List.mem_append_left _ he_v₁))
              exact not_isClumped_of_mem_sep he_v₁ List.mem_cons_self hm₀ hm₀e hcl_e
          obtain ⟨z, hz_eq, _, hz_not_cl⟩ :=
            exists_leftmostNonClumped_of_not_isSorted hseg₁_unsort
          have hz_cl_seg₁ : IsClumped (phiAba seg₁) z := isClumped_phiAba_leftmostNonClumped hz_eq
          have hz_not_M : z ∉ M := by
            intro hzM
            have hzM_fin : z ∈ M.toFinset := List.mem_toFinset.mpr hzM
            have hz_v₁_not : z ∉ v₁ := fun h ↦
              Finset.disjoint_left.mp hdML₁ hzM_fin
                (List.mem_toFinset.mpr (List.mem_cons_of_mem d h))
            have hz_v₂_not : z ∉ v₂ := fun h ↦
              Finset.disjoint_left.mp hdML₁ hzM_fin
                (hfin ▸ List.mem_toFinset.mpr (hL₂_eq ▸ List.mem_append_left _ h))
            exact hz_not_cl (isClumped_append_around_of_not_mem hz_v₁_not hz_v₂_not (hM z hzM))
          have hz_cnt2 : 2 ≤ seg₁.count z := count_ge_two_of_not_isClumped hz_not_cl
          have hv₁_le1 : v₁.count z ≤ 1 := List.nodup_iff_count_le_one.mp hnd₁.2 z
          have hM_cnt0 : M.count z = 0 := List.count_eq_zero_of_not_mem hz_not_M
          have hz_v₂ : z ∈ v₂ := by
            have hcnt : seg₁.count z = v₁.count z + M.count z + v₂.count z := by
              simp [seg₁, List.count_append, Nat.add_assoc]
            exact List.count_pos_iff.mp (by omega)
          have hz_v₁ : z ∈ v₁ := by
            have hv₂_nd : v₂.Nodup := (List.nodup_append.mp hnd₂').1
            have hv₂_le1 : v₂.count z ≤ 1 := List.nodup_iff_count_le_one.mp hv₂_nd z
            have hcnt : seg₁.count z = v₁.count z + M.count z + v₂.count z := by
              simp [seg₁, List.count_append, Nat.add_assoc]
            exact List.count_pos_iff.mp (by omega)
          have hz_L₁_fin : z ∈ (d :: v₁).toFinset :=
            List.mem_toFinset.mpr (List.mem_cons_of_mem d hz_v₁)
          have hz_not_dv₃ : z ∉ d :: v₃ := fun h ↦
            (List.nodup_append.mp hnd₂').2.2 z hz_v₂ _ h rfl
          have hzd : z ≠ d := fun h ↦ hz_not_dv₃ (h ▸ List.mem_cons_self)
          have hzv₃ : z ∉ v₃ := fun h ↦ hz_not_dv₃ (List.mem_cons_of_mem d h)
          have hz_not_P : z ∉ P := fun h ↦
            Finset.disjoint_left.mp hdPL₁ (List.mem_toFinset.mpr h) hz_L₁_fin
          have hz_not_S : z ∉ S := fun h ↦
            Finset.disjoint_left.mp hdSL₁ (List.mem_toFinset.mpr h) hz_L₁_fin
          have hz_not_rest : z ∉ phiAba seg₂ ++ [d, d] ++ phiAba P := by
            simp only [List.mem_append, mem_phiAba, seg₂, not_or]
            refine ⟨⟨⟨hzv₃, hz_not_S⟩, ?_⟩, hz_not_P⟩
            simp [hzd]
          have hz_cl_phiW : IsClumped (phiAba W) z := by
            have hassoc : phiAba W = [] ++ phiAba seg₁ ++ (phiAba seg₂ ++ [d, d] ++ phiAba P) := by
              simp [hphiW_split, List.append_assoc]
            rw [hassoc]
            exact isClumped_append_around_of_not_mem (by simp) hz_not_rest hz_cl_seg₁
          have hd_cl_phiW : IsClumped (phiAba W) d := by
            have hd_pre : d ∉ phiAba seg₁ ++ phiAba seg₂ := by
              rw [List.mem_append, mem_phiAba, mem_phiAba, not_or]
              exact ⟨hd_seg₁, hd_seg₂⟩
            have hd_post : d ∉ phiAba P := by rwa [mem_phiAba]
            rw [hphiW_split]
            exact isClumped_append_around_of_not_mem hd_pre hd_post
              (by
                rw [isClumped_iff_exists_replicate]
                exact ⟨[], [], 2, by simp, by simp, rfl⟩)
          let bigSet : Finset A := insert d (insert z PMS)
          have hd_not_PMS : d ∉ PMS := Finset.disjoint_right.mp hdPMS_L₁ hd_L₁
          have hz_not_PMS : z ∉ PMS := Finset.disjoint_right.mp hdPMS_L₁ hz_L₁_fin
          have hbig_card : bigSet.card = PMS.card + 2 := by
            dsimp [bigSet]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
            · exact hz_not_PMS
            · simp [hzd.symm, hd_not_PMS]
          have hbig_sub :
              bigSet ⊆ (phiAba W).toFinset.filter (fun x ↦ IsClumped (phiAba W) x) := by
            intro x hx
            simp only [bigSet, Finset.mem_insert] at hx
            simp only [Finset.mem_filter, List.mem_toFinset, mem_phiAba]
            rcases hx with rfl | rfl | hxPMS
            · exact ⟨by simp [W], hd_cl_phiW⟩
            · exact ⟨by simp [W, hz_v₁], hz_cl_phiW⟩
            · have hxW : x ∈ W := by
                have hx_fin : x ∈ W.toFinset := by
                  rw [hW_fin]
                  exact Finset.mem_union_left _ hxPMS
                exact List.mem_toFinset.mp hx_fin
              have hclW : IsClumped W x := by
                have hmem_f : x ∈ W.toFinset.filter (fun y ↦ IsClumped W y) := by
                  rwa [hcl_W_set]
                exact (Finset.mem_filter.mp hmem_f).2
              exact ⟨hxW, isClumped_phiAba_of_isClumped hclW⟩
          have hle_big := Finset.card_le_card hbig_sub
          rw [hbig_card] at hle_big
          change PMS.card + 2 ≤ clumpedCount (phiAba W) at hle_big
          omega
      subst hv₂_nil
      simp only [List.nil_append] at hL₂_eq
      have hv₃_nd : v₃.Nodup := (List.nodup_cons.mp (hL₂_eq ▸ hnd₂)).2
      have hv_fin : v₁.toFinset = v₃.toFinset := by
        have hf : (d :: v₁).toFinset.erase d = (d :: v₃).toFinset.erase d := by
          rw [← hL₂_eq, hfin]
        simp only [List.toFinset_cons] at hf
        rwa [Finset.erase_insert (by simpa using hnd₁.1),
          Finset.erase_insert (by simpa using hdv₃)] at hf
      have hv₁_disj_M : ∀ x ∈ v₁, x ∉ M := fun x hx hM_mem ↦
        Finset.disjoint_left.mp hdML₁ (List.mem_toFinset.mpr hM_mem)
          (List.mem_toFinset.mpr (List.mem_cons_of_mem d hx))
      have hv₃_disj_S : ∀ x ∈ v₃, x ∉ S := fun x hx hS_mem ↦
        Finset.disjoint_left.mp hdSL₁ (List.mem_toFinset.mpr hS_mem)
          (hfin ▸ List.mem_toFinset.mpr (hL₂_eq ▸ List.mem_cons_of_mem d hx))
      have hphi_seg₁ : phiAba seg₁ = phiAba M ++ rev v₁ := by
        simpa [seg₁] using phiAba_nodup_append_disjoint hnd₁.2 hv₁_disj_M
      have hphi_seg₂ : phiAba seg₂ = phiAba S ++ rev v₃ := by
        simpa [seg₂] using phiAba_nodup_append_disjoint hv₃_nd hv₃_disj_S
      let P' := phiAba M
      let L₁' := rev v₁
      let M' := phiAba S
      let L₂' := rev v₃
      let S' := List.replicate 2 d ++ phiAba P
      have hphiW_next : phiAba W = P' ++ L₁' ++ M' ++ L₂' ++ S' := by
        rw [hphiW_split, hphi_seg₁, hphi_seg₂]
        simp [P', L₁', M', L₂', S', List.append_assoc]
      have htoFin_phi : ∀ u : List A, (phiAba u).toFinset = u.toFinset := by
        intro u
        ext x
        simp
      have htoFin_rev : ∀ u : List A, (rev u).toFinset = u.toFinset := by
        intro u
        ext x
        simp [rev_def]
      have hS'_fin : S'.toFinset = insert d P.toFinset := by
        ext x
        simp [S']
      have hv₁_sub : v₁.toFinset ⊆ (d :: v₁).toFinset := by
        intro x hx
        simp [List.mem_toFinset.mp hx]
      have hd_not_v₁_fin : d ∉ v₁.toFinset := by simpa using hnd₁.1
      have hd_not_M_fin : d ∉ M.toFinset := by simpa using hd_not_M
      have hd_not_S_fin : d ∉ S.toFinset := by simpa using hd_not_S
      have hP'_sort : IsSorted P' := hM.phiAba
      have hM'_sort : IsSorted M' := hS.phiAba
      have hS'_sort : IsSorted S' :=
        isSorted_replicate_append_of_not_mem 2 (by rwa [mem_phiAba]) hP.phiAba
      have hM'_ne : M' ≠ [] := by
        intro hnil
        have hl : S.length = 0 := by
          rw [← length_phiAba S]
          simpa [M'] using congrArg List.length hnil
        exact hS_ne (List.eq_nil_of_length_eq_zero hl)
      have hS'_ne : S' ≠ [] := by simp [S']
      have hL₁'_nd : L₁'.Nodup := by simpa [L₁', rev_def] using List.nodup_reverse.mpr hnd₁.2
      have hL₂'_nd : L₂'.Nodup := by simpa [L₂', rev_def] using List.nodup_reverse.mpr hv₃_nd
      have hL₁'_len : L₁'.length = r' + 1 := by simp [L₁', hv₁_len]
      have hL'_fin : L₁'.toFinset = L₂'.toFinset := by
        rw [htoFin_rev, htoFin_rev, hv_fin]
      have hdP'M' : Disjoint P'.toFinset M'.toFinset := by
        rw [htoFin_phi, htoFin_phi]
        exact hdMS
      have hdP'S' : Disjoint P'.toFinset S'.toFinset := by
        rw [htoFin_phi, hS'_fin, Finset.disjoint_insert_right]
        exact ⟨hd_not_M_fin, hdPM.symm⟩
      have hdM'S' : Disjoint M'.toFinset S'.toFinset := by
        rw [htoFin_phi, hS'_fin, Finset.disjoint_insert_right]
        exact ⟨hd_not_S_fin, hdPS.symm⟩
      have hdP'L₁' : Disjoint P'.toFinset L₁'.toFinset := by
        rw [htoFin_phi, htoFin_rev]
        exact hdML₁.mono_right hv₁_sub
      have hdM'L₁' : Disjoint M'.toFinset L₁'.toFinset := by
        rw [htoFin_phi, htoFin_rev]
        exact hdSL₁.mono_right hv₁_sub
      have hdS'L₁' : Disjoint S'.toFinset L₁'.toFinset := by
        rw [hS'_fin, htoFin_rev, Finset.disjoint_insert_left]
        exact ⟨hd_not_v₁_fin, hdPL₁.mono_right hv₁_sub⟩
      have hunsort' : ¬ IsSorted (phiAbaIter ((r' + 1) - 1) (P' ++ L₁' ++ M' ++ L₂' ++ S')) := by
        have hstep : phiAbaIter ((r' + 2) - 1) W =
            phiAbaIter ((r' + 1) - 1) (P' ++ L₁' ++ M' ++ L₂' ++ S') := by
          change phiAbaIter (r' + 1) W = phiAbaIter r' (P' ++ L₁' ++ M' ++ L₂' ++ S')
          rw [phiAbaIter_succ, hphiW_next]
        rwa [← hstep]
      have hrev_eq : L₁' = L₂' :=
        five_segment_unsorted_eq (r' + 1) P' L₁' M' L₂' S'
          (by omega) hL₁'_nd hL₂'_nd hL₁'_len hL'_fin
          hP'_sort hM'_sort hS'_sort hM'_ne hS'_ne
          hdP'M' hdP'S' hdM'S' hdP'L₁' hdM'L₁' hdS'L₁' hunsort'
      have hv_eq : v₁ = v₃ := by
        rw [← rev_rev v₁, ← rev_rev v₃]
        exact congrArg rev hrev_eq
      rw [hL₂_eq, hv_eq]

private theorem subchunk_nodup_of_clumped_bound {q s₁ s₂ : List A} {b : A}
    (hq_cl0 : clumpedCount q = 0)
    (hq_cnt2 : ∀ a ∈ q, q.count a = 2)
    (hq_eq : q = [b] ++ s₁ ++ [b] ++ s₂)
    (hbs₁ : b ∉ s₁)
    (hno_extra : ∀ z ∈ s₁, ¬ IsClumped (phiAba s₁) z ∨ z ∈ s₂) :
    s₁.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro c
  by_cases hcs₁ : c ∈ s₁
  · have hcb : c ≠ b := fun h ↦ hbs₁ (h ▸ hcs₁)
    have hcnt_q : q.count c = 2 := hq_cnt2 c (by simp [hq_eq, hcs₁])
    have hcnt_sum : s₁.count c + s₂.count c = 2 :=
      (count_two_occ_split hq_eq hcb).symm.trans hcnt_q
    by_contra hgt1
    have hs₁_c2 : s₁.count c = 2 := by omega
    have hs₂_c0 : s₂.count c = 0 := by omega
    have hcs₂_not : c ∉ s₂ := List.count_eq_zero.mp hs₂_c0
    by_cases hcl_s₁_c : IsClumped s₁ c
    · have hcl_q_c : IsClumped q c := by
        rw [hq_eq]
        have hpre : c ∉ ([b] : List A) := by simp [hcb]
        have hpost : c ∉ [b] ++ s₂ := by simp [hcb, hcs₂_not]
        have h := isClumped_append_around_of_not_mem hpre hpost hcl_s₁_c
        simpa [List.append_assoc] using h
      have hpos : 0 < clumpedCount q :=
        Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (by simp [hq_eq, hcs₁]), hcl_q_c⟩⟩
      omega
    · have hs₁_unsort : ¬ IsSorted s₁ := fun hs ↦ hcl_s₁_c (hs c hcs₁)
      obtain ⟨z, hz_eq, hz_mem, hz_not_cl⟩ :=
        exists_leftmostNonClumped_of_not_isSorted hs₁_unsort
      have hz_cl_phi : IsClumped (phiAba s₁) z := isClumped_phiAba_leftmostNonClumped hz_eq
      have hz_cnt2 : 2 ≤ s₁.count z := count_ge_two_of_not_isClumped hz_not_cl
      have hzb : z ≠ b := fun h ↦ hbs₁ (h ▸ hz_mem)
      have hz_q2 : q.count z = 2 := hq_cnt2 z (by simp [hq_eq, hz_mem])
      have hz_sum : s₁.count z + s₂.count z = 2 :=
        (count_two_occ_split hq_eq hzb).symm.trans hz_q2
      have hzs₂_not : z ∉ s₂ := List.count_eq_zero.mp (by omega)
      rcases hno_extra z hz_mem with hnot_cl | hmem_s₂
      · exact hnot_cl hz_cl_phi
      · exact hzs₂_not hmem_s₂
  · simp [List.count_eq_zero_of_not_mem hcs₁]

/-- **Unified Tail-Unsorted Characterization**:
For all $k \ge 2$, any word `q` with $N(q) = k$ and $|q| \le 2k$, any fresh alphabet $x \notin q$,
and any $\ell \ge 1$, $\phi_{aba}^{k-1}(q x^\ell)$ is unsorted if and only if
$q = (q_1 \cdots q_k)^2$ with $q_1, \dots, q_k$ pairwise distinct. -/
theorem tail_unsorted_iff_double {k l : ℕ} {q : List A} {x : A}
    (hk : 2 ≤ k) (hl : 1 ≤ l) (hnum : numAlphabets q = k)
    (hlen : q.length ≤ 2 * k) (hx : x ∉ q) :
    ¬ IsSorted (phiAbaIter (k - 1) (q ++ List.replicate l x)) ↔
      (q = q.take k ++ q.take k ∧ (q.take k).Nodup) := by
  refine ⟨fun hunsort ↦ ?_, fun ⟨hq_double, hnd_take⟩ ↦ ?_⟩
  · let w₀ := q ++ List.replicate l x
    have hl_ne : l ≠ 0 := by omega
    have hw₀_fin : w₀.toFinset = insert x q.toFinset := by
      ext y
      simp only [w₀, List.toFinset_append, Finset.mem_union, Finset.mem_insert,
        List.mem_toFinset, List.mem_replicate]
      refine ⟨?_, ?_⟩
      · rintro (hy | ⟨-, rfl⟩)
        · exact Or.inr hy
        · exact Or.inl rfl
      · rintro (rfl | hy)
        · exact Or.inr ⟨hl_ne, rfl⟩
        · exact Or.inl hy
    have hnum_w₀ : numAlphabets w₀ = k + 1 := by
      rw [numAlphabets_def] at hnum ⊢
      rw [hw₀_fin, Finset.card_insert_of_notMem (by simpa using hx), hnum]
    have hcl_w₀_x : IsClumped w₀ x := by
      rw [isClumped_iff_exists_replicate]
      exact ⟨q, [], l, hx, by simp, by simp [w₀]⟩
    have hcl_w₀_eq :
        w₀.toFinset.filter (fun y ↦ IsClumped w₀ y) =
          insert x (q.toFinset.filter (fun y ↦ IsClumped q y)) := by
      ext y
      simp only [Finset.mem_filter, hw₀_fin, Finset.mem_insert, List.mem_toFinset]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | hyq, hcly⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyq, isClumped_of_append_left hcly⟩
      · rintro (rfl | ⟨hyq, hcly⟩)
        · exact ⟨Or.inl rfl, hcl_w₀_x⟩
        · refine ⟨Or.inr hyq, ?_⟩
          have hyx : y ≠ x := fun h ↦ hx (h ▸ hyq)
          have hnot_rep : y ∉ List.replicate l x := fun h ↦ hyx (List.eq_of_mem_replicate h)
          have h := isClumped_append_around_of_not_mem (pre := ([] : List A))
            (by simp) hnot_rep hcly
          simpa [w₀] using h
    have hC_w₀ : clumpedCount w₀ = clumpedCount q + 1 := by
      simp only [clumpedCount_def]
      rw [hcl_w₀_eq, Finset.card_insert_of_notMem]
      simp [hx]
    have hnot_sort_j : ∀ j ≤ k - 1, ¬ IsSorted (phiAbaIter j w₀) := by
      intro j hj hsort
      have hrem : k - 1 = (k - 1 - j) + j := by omega
      rw [hrem, phiAbaIter_add] at hunsort
      exact hunsort (hsort.phiAbaIter _)
    have hgap : ∀ d ≤ k - 1,
        clumpedCount w₀ + d ≤ clumpedCount (phiAbaIter d w₀) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ihd =>
        have h1 := ihd (by omega)
        have h2 := corollary_2_2 (hnot_sort_j d (by omega))
        rw [phiAbaIter_succ']
        omega
    have hstep_all := hgap (k - 1) (le_refl _)
    have hle_num := clumpedCount_le_numAlphabets (phiAbaIter (k - 1) w₀)
    rw [numAlphabets_phiAbaIter, hnum_w₀] at hle_num
    have hne_num : clumpedCount (phiAbaIter (k - 1) w₀) ≠ k + 1 := by
      intro heq
      apply hnot_sort_j (k - 1) (le_refl _)
      rw [isSorted_iff_clumpedCount_eq_numAlphabets, numAlphabets_phiAbaIter, hnum_w₀]
      exact heq
    have hC_q : clumpedCount q = 0 := by omega
    have hC_w₁ : clumpedCount (phiAba w₀) = 2 := by
      have hlow1 : clumpedCount w₀ < clumpedCount (phiAba w₀) :=
        corollary_2_2 (hnot_sort_j 0 (Nat.zero_le _))
      have hgap1 : ∀ d ≤ k - 2,
          clumpedCount (phiAba w₀) + d ≤ clumpedCount (phiAbaIter (d + 1) w₀) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ihd =>
          have h1 := ihd (by omega)
          have h2 := corollary_2_2 (hnot_sort_j (d + 1) (by omega))
          rw [phiAbaIter_succ']
          omega
      have hstep1 := hgap1 (k - 2) (by omega)
      have hk_idx : (k - 2) + 1 = k - 1 := by omega
      rw [hk_idx] at hstep1
      omega
    obtain ⟨hq_len, hq_cnt2⟩ :=
      count_eq_two_of_clumpedCount_zero hC_q (by simpa [hnum] using hlen)
    rw [hnum] at hq_len
    cases q with
    | nil =>
      simp only [List.length_nil] at hq_len
      omega
    | cons b rest =>
      obtain ⟨u₁, u₂, hbu₁, hbu₂, hq_split⟩ :=
        split_two_occ_cons (hq_cnt2 b List.mem_cons_self)
      have hxb : x ≠ b := fun h ↦ hx (h ▸ List.mem_cons_self)
      have hxu₁ : x ∉ u₁ := fun h ↦ hx (hq_split ▸ by simp [h])
      have hxu₂ : x ∉ u₂ := fun h ↦ hx (hq_split ▸ by simp [h])
      have hw₀_split : w₀ = [b] ++ u₁ ++ [b] ++ (u₂ ++ List.replicate l x) := by
        change (b :: rest) ++ List.replicate l x = _
        rw [hq_split]
        simp [List.append_assoc]
      have hb_u₂x : b ∉ u₂ ++ List.replicate l x := by
        rw [List.mem_append, not_or]
        exact ⟨hbu₂, fun h ↦ hxb.symm (List.eq_of_mem_replicate h)⟩
      have hphi_w₀ : phiAba w₀ = phiAba u₁ ++ phiAba (u₂ ++ List.replicate l x) ++ [b, b] := by
        rw [hw₀_split]
        exact phiAba_two_occ hbu₁ hb_u₂x
      have hcl_w₁_x : IsClumped (phiAba w₀) x := isClumped_phiAba_of_isClumped hcl_w₀_x
      have hcl_w₁_b : IsClumped (phiAba w₀) b := by
        rw [hphi_w₀, isClumped_iff_exists_replicate]
        refine ⟨phiAba u₁ ++ phiAba (u₂ ++ List.replicate l x), [], 2, ?_, by simp, by simp⟩
        rw [List.mem_append, mem_phiAba, mem_phiAba, not_or]
        exact ⟨hbu₁, hb_u₂x⟩
      have hno_third_clumped : ∀ z ∈ w₀, IsClumped (phiAba w₀) z → z = x ∨ z = b := by
        intro z hzw₀ hclz
        by_contra hne
        rw [not_or] at hne
        let S3 : Finset A := insert z {x, b}
        have hcard3 : S3.card = 3 := by
          dsimp [S3]
          rw [Finset.card_insert_of_notMem, Finset.card_pair hxb]
          simp [hne.1, hne.2]
        have hsub3 : S3 ⊆ (phiAba w₀).toFinset.filter (fun y ↦ IsClumped (phiAba w₀) y) := by
          intro y hy
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hy
          simp only [Finset.mem_filter, List.mem_toFinset, mem_phiAba]
          rcases hy with rfl | rfl | rfl
          · exact ⟨hzw₀, hclz⟩
          · refine ⟨?_, hcl_w₁_x⟩
            change y ∈ (b :: rest) ++ List.replicate l y
            exact List.mem_append_right _ (List.mem_replicate.mpr ⟨hl_ne, rfl⟩)
          · exact ⟨by simp [w₀], hcl_w₁_b⟩
        have hle3 := Finset.card_le_card hsub3
        rw [hcard3] at hle3
        change 3 ≤ clumpedCount (phiAba w₀) at hle3
        omega
      have hu₁_nd : u₁.Nodup := by
        refine subchunk_nodup_of_clumped_bound hC_q hq_cnt2 hq_split hbu₁ fun z hzu₁ ↦ ?_
        by_cases hzu₂ : z ∈ u₂
        · exact Or.inr hzu₂
        · left
          intro hcl_z
          have hzx : z ≠ x := fun h ↦ hxu₁ (h ▸ hzu₁)
          have hzb : z ≠ b := fun h ↦ hbu₁ (h ▸ hzu₁)
          have hz_post : z ∉ phiAba (u₂ ++ List.replicate l x) ++ [b, b] := by
            rw [List.mem_append, mem_phiAba, List.mem_append, not_or, not_or]
            refine ⟨⟨hzu₂, fun h ↦ hzx (List.eq_of_mem_replicate h)⟩, ?_⟩
            simp [hzb]
          have hcl_w₁_z : IsClumped (phiAba w₀) z := by
            have hassoc : phiAba w₀ =
                [] ++ phiAba u₁ ++ (phiAba (u₂ ++ List.replicate l x) ++ [b, b]) := by
              simp [hphi_w₀, List.append_assoc]
            rw [hassoc]
            exact isClumped_append_around_of_not_mem (by simp) hz_post hcl_z
          have hz_w₀ : z ∈ w₀ := by
            rw [hw₀_split]
            simp [hzu₁]
          rcases hno_third_clumped z hz_w₀ hcl_w₁_z with rfl | rfl
          · exact hzx rfl
          · exact hzb rfl
      have hu₂_nd : u₂.Nodup := by
        rw [List.nodup_iff_count_le_one]
        intro c
        by_cases hcu₂ : c ∈ u₂
        · have hcb : c ≠ b := fun h ↦ hbu₂ (h ▸ hcu₂)
          have hcnt_q : (b :: rest).count c = 2 := hq_cnt2 c (hq_split ▸ by simp [hcu₂])
          have hcnt_sum : u₁.count c + u₂.count c = 2 :=
            (count_two_occ_split hq_split hcb).symm.trans hcnt_q
          by_contra hgt1
          have hu₂_c2 : u₂.count c = 2 := by omega
          have hu₁_c0 : u₁.count c = 0 := by omega
          have hcu₁_not : c ∉ u₁ := List.count_eq_zero.mp hu₁_c0
          by_cases hcl_u₂_c : IsClumped u₂ c
          · have hcl_q_c : IsClumped (b :: rest) c := by
              rw [hq_split]
              have hpre : c ∉ [b] ++ u₁ ++ [b] := by simp [hcb, hcu₁_not]
              have h := isClumped_append_around_of_not_mem (post := ([] : List A))
                hpre (by simp) hcl_u₂_c
              simpa [List.append_assoc] using h
            have hpos : 0 < clumpedCount (b :: rest) :=
              Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr
                ⟨List.mem_toFinset.mpr (hq_split ▸ by simp [hcu₂]), hcl_q_c⟩⟩
            omega
          · have hu₂x_unsort : ¬ IsSorted (u₂ ++ List.replicate l x) := fun hs ↦
              hcl_u₂_c (isClumped_of_append_left (hs c (List.mem_append_left _ hcu₂)))
            obtain ⟨z, hz_eq, hz_mem, hz_not_cl⟩ :=
              exists_leftmostNonClumped_of_not_isSorted hu₂x_unsort
            have hz_cl_phi : IsClumped (phiAba (u₂ ++ List.replicate l x)) z :=
              isClumped_phiAba_leftmostNonClumped hz_eq
            have hcl_u2x_x : IsClumped (u₂ ++ List.replicate l x) x := by
              rw [isClumped_iff_exists_replicate]
              exact ⟨u₂, [], l, hxu₂, by simp, by simp⟩
            have hzx : z ≠ x := fun h ↦ hz_not_cl (h ▸ hcl_u2x_x)
            have hz_cnt2 : 2 ≤ (u₂ ++ List.replicate l x).count z :=
              count_ge_two_of_not_isClumped hz_not_cl
            have hrep_cnt0 : (List.replicate l x).count z = 0 :=
              List.count_eq_zero_of_not_mem fun h ↦ hzx (List.eq_of_mem_replicate h)
            have hzu₂_c2 : 2 ≤ u₂.count z := by
              rw [List.count_append, hrep_cnt0, Nat.add_zero] at hz_cnt2
              exact hz_cnt2
            have hzu₂_mem : z ∈ u₂ := List.count_pos_iff.mp (by omega)
            have hzb : z ≠ b := fun h ↦ hbu₂ (h ▸ hzu₂_mem)
            have hz_q2 : (b :: rest).count z = 2 := hq_cnt2 z (hq_split ▸ by simp [hzu₂_mem])
            have hz_sum : u₁.count z + u₂.count z = 2 :=
              (count_two_occ_split hq_split hzb).symm.trans hz_q2
            have hzu₁_not : z ∉ u₁ := List.count_eq_zero.mp (by omega)
            have hcl_w₁_z : IsClumped (phiAba w₀) z := by
              rw [hphi_w₀]
              exact isClumped_append_around_of_not_mem
                (by rwa [mem_phiAba]) (by simp [hzb]) hz_cl_phi
            have hz_w₀ : z ∈ w₀ := by
              rw [hw₀_split]
              simp [hzu₂_mem]
            rcases hno_third_clumped z hz_w₀ hcl_w₁_z with rfl | rfl
            · exact hzx rfl
            · exact hzb rfl
        · simp [List.count_eq_zero_of_not_mem hcu₂]
      have hu_fin_eq : u₁.toFinset = (b :: rest).toFinset.erase b ∧
          u₂.toFinset = (b :: rest).toFinset.erase b := by
        constructor
        · ext c
          simp only [List.mem_toFinset, Finset.mem_erase]
          refine ⟨fun h ↦ ⟨fun hb ↦ hbu₁ (hb ▸ h), hq_split ▸ by simp [h]⟩, fun ⟨hcb, hcq⟩ ↦ ?_⟩
          have hc2 : u₁.count c + u₂.count c = 2 :=
            (count_two_occ_split hq_split hcb).symm.trans (hq_cnt2 c hcq)
          have hu₂_le1 : u₂.count c ≤ 1 := List.nodup_iff_count_le_one.mp hu₂_nd c
          exact List.count_pos_iff.mp (by omega)
        · ext c
          simp only [List.mem_toFinset, Finset.mem_erase]
          refine ⟨fun h ↦ ⟨fun hb ↦ hbu₂ (hb ▸ h), hq_split ▸ by simp [h]⟩, fun ⟨hcb, hcq⟩ ↦ ?_⟩
          have hc2 : u₁.count c + u₂.count c = 2 :=
            (count_two_occ_split hq_split hcb).symm.trans (hq_cnt2 c hcq)
          have hu₁_le1 : u₁.count c ≤ 1 := List.nodup_iff_count_le_one.mp hu₁_nd c
          exact List.count_pos_iff.mp (by omega)
      have hu₁_len : u₁.length = k - 1 := by
        rw [← List.toFinset_card_of_nodup hu₁_nd, hu_fin_eq.1,
          Finset.card_erase_of_mem (List.mem_toFinset.mpr List.mem_cons_self)]
        exact congrArg (· - 1) hnum
      have hphi_w₀_form :
          phiAba w₀ =
            [] ++ rev u₁ ++ List.replicate l x ++ rev u₂ ++ List.replicate 2 b := by
        rw [hphi_w₀, phiAba_nodup hu₁_nd, phiAba_nodup_append_replicate hu₂_nd hxu₂ l]
        simp [List.append_assoc]
      have hrev_eq : rev u₁ = rev u₂ := by
        refine five_segment_unsorted_eq (k - 1) [] (rev u₁) (List.replicate l x)
          (rev u₂) (List.replicate 2 b) (by omega)
          (by simpa [rev_def] using List.nodup_reverse.mpr hu₁_nd)
          (by simpa [rev_def] using List.nodup_reverse.mpr hu₂_nd)
          (by simp [hu₁_len])
          (by rw [toFinset_rev, toFinset_rev, hu_fin_eq.1, hu_fin_eq.2])
          isSorted_nil
          (isSorted_replicate l x)
          (isSorted_replicate 2 b)
          (by simp [hl_ne])
          (by simp)
          (by simp) (by simp)
          (by
            rw [Finset.disjoint_left]
            intro y hy₁ hy₂
            have hyx : y = x := List.eq_of_mem_replicate (List.mem_toFinset.mp hy₁)
            have hyb : y = b := List.eq_of_mem_replicate (List.mem_toFinset.mp hy₂)
            exact hxb (hyx.symm.trans hyb))
          (by simp)
          (by
            rw [Finset.disjoint_left]
            intro y hy₁ hy₂
            have hyx : y = x := List.eq_of_mem_replicate (List.mem_toFinset.mp hy₁)
            have hyu : y ∈ u₁ := by simpa [rev_def] using List.mem_toFinset.mp hy₂
            exact hxu₁ (hyx ▸ hyu))
          (by
            rw [Finset.disjoint_left]
            intro y hy₁ hy₂
            have hyb : y = b := List.eq_of_mem_replicate (List.mem_toFinset.mp hy₁)
            have hyu : y ∈ u₁ := by simpa [rev_def] using List.mem_toFinset.mp hy₂
            exact hbu₁ (hyb ▸ hyu))
          ?_
        have hstep : phiAbaIter (k - 1) w₀ =
            phiAbaIter ((k - 1) - 1)
              ([] ++ rev u₁ ++ List.replicate l x ++ rev u₂ ++ List.replicate 2 b) := by
          have hk1 : k - 1 = ((k - 1) - 1) + 1 := by omega
          conv_lhs => rw [hk1]
          rw [phiAbaIter_succ, hphi_w₀_form]
        rwa [← hstep]
      have hu_eq : u₁ = u₂ := by
        rw [← rev_rev u₁, ← rev_rev u₂]
        exact congrArg rev hrev_eq
      subst hu_eq
      have htake_eq : (b :: rest).take k = b :: u₁ := by
        have hk_len : (b :: u₁).length = k := by
          simp [hu₁_len]
          omega
        have hq_form : b :: rest = (b :: u₁) ++ (b :: u₁) := by
          simpa [List.append_assoc] using hq_split
        rw [hq_form, ← hk_len, List.take_left]
      rw [htake_eq]
      refine ⟨by simpa [List.append_assoc] using hq_split, List.nodup_cons.mpr ⟨hbu₁, hu₁_nd⟩⟩
  · let u := q.take k
    have hu_len : u.length = k := by
      have hlen_q : q.length = 2 * u.length := by
        have hl1 := congrArg List.length hq_double
        simp only [List.length_append] at hl1
        change q.length = u.length + u.length at hl1
        omega
      have hnum_u : numAlphabets q = u.length := by
        rw [hq_double]
        rw [numAlphabets_def]
        have hfin_uu : (u ++ u).toFinset = u.toFinset := by simp
        rw [hfin_uu, List.toFinset_card_of_nodup hnd_take]
      omega
    have hxu : x ∉ u := fun h ↦ hx (hq_double ▸ List.mem_append_left _ h)
    by_cases hk2 : k = 2
    · subst hk2
      have hu_nd : u.Nodup := hnd_take
      have hq_uu : q = u ++ u := hq_double
      rcases u with _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩
      · simp at hu_len
      · simp at hu_len
      · have hb₁₂ : b₁ ≠ b₂ := fun h ↦ (List.nodup_cons.mp hu_nd).1 (h ▸ List.mem_cons_self)
        have hxb₁ : x ≠ b₁ := fun h ↦ hxu (h ▸ List.mem_cons_self)
        have hxb₂ : x ≠ b₂ := fun h ↦ hxu (h ▸ List.mem_cons_of_mem b₁ List.mem_cons_self)
        have hphi1 : phiAba (q ++ List.replicate l x) =
            [b₂] ++ List.replicate l x ++ [b₂, b₁, b₁] := by
          have hform : q ++ List.replicate l x =
              [b₁] ++ [b₂] ++ [b₁] ++ ([b₂] ++ List.replicate l x) := by
            rw [hq_uu]
            rfl
          rw [hform, phiAba_two_occ (by simp [hb₁₂]) (by simp [hb₁₂, hxb₁.symm])]
          have hnd2 : ([b₂] : List A).Nodup := by simp
          rw [phiAba_nodup hnd2, phiAba_nodup_append_replicate hnd2 (by simp [hxb₂]) l]
          simp [List.append_assoc]
        intro hsort
        change IsSorted (phiAba (q ++ List.replicate l x)) at hsort
        rw [hphi1] at hsort
        have hcl_b₂ := hsort b₂ List.mem_cons_self
        have hx_rep : x ∈ List.replicate l x := List.mem_replicate.mpr ⟨by omega, rfl⟩
        exact not_isClumped_of_mem_sep (u := [b₂]) (m := List.replicate l x)
          (v := [b₂, b₁, b₁]) List.mem_cons_self List.mem_cons_self hx_rep hxb₂ hcl_b₂
      · simp at hu_len
    · have hk3 : 3 ≤ k := by omega
      have hunsort_q : ¬ IsSorted (phiAbaIter (k - 1) q) := by
        have hqw : q = wordPow u 2 := by
          change q = u ++ (u ++ [])
          rw [List.append_nil]
          exact hq_double
        rw [hqw, ← hu_len]
        exact not_isSorted_phiAbaIter_wordPow_two hnd_take (by omega)
      have hcl_x : IsClumped (q ++ List.replicate l x) x := by
        rw [isClumped_iff_exists_replicate]
        exact ⟨q, [], l, hx, by simp, by simp⟩
      intro hsort
      apply hunsort_q
      have hfilt_s := hsort.filter (· ≠ x)
      rw [filter_ne_phiAbaIter_of_isClumped (k - 1) hcl_x] at hfilt_s
      have h1 : q.filter (· ≠ x) = q := by
        rw [List.filter_eq_self]
        intro y hy
        exact decide_eq_true (fun h : y = x ↦ hx (h ▸ hy))
      have h2 : (List.replicate l x).filter (· ≠ x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp [List.eq_of_mem_replicate hy]
      rw [List.filter_append, h1, h2, List.append_nil] at hfilt_s
      exact hfilt_s

/-- Structural form of **Theorem 1.1** (`introduction.tex`, lines 166–168):
if $|p| \le 2N(p)$ with $N(p) \ge 3$ and `p` is not sorted after applying $\phi_{aba}^{N(p)-1}$,
then $p = (p_1 \cdots p_{N(p)})^2$ with $p_1, \dots, p_{N(p)}$ pairwise distinct. -/
theorem theorem_1_1_structural {p : List A}
    (hN : 3 ≤ numAlphabets p) (hlen : p.length ≤ 2 * numAlphabets p)
    (hunsort : ¬ IsSorted (phiAbaIter (numAlphabets p - 1) p)) :
    p = wordPow (p.take (numAlphabets p)) 2 ∧ (p.take (numAlphabets p)).Nodup := by
  let N := numAlphabets p
  have hC0 : clumpedCount p = 0 := by
    simpa using corollary_2_3 hunsort (Nat.zero_le _)
  have hC1 : clumpedCount (phiAba p) = 1 := by
    simpa using corollary_2_3 hunsort (by omega : 1 ≤ N)
  obtain ⟨hp_len, hp_cnt2⟩ := count_eq_two_of_clumpedCount_zero hC0 hlen
  cases p with
  | nil => simp at hN
  | cons p₁ rest =>
    obtain ⟨s₁, s₂, hp₁s₁, hp₁s₂, hp_split⟩ :=
      split_two_occ_cons (hp_cnt2 p₁ List.mem_cons_self)
    have hphi_p : phiAba (p₁ :: rest) = phiAba s₁ ++ phiAba s₂ ++ [p₁, p₁] := by
      rw [hp_split]
      exact phiAba_two_occ hp₁s₁ hp₁s₂
    have hcl_p₁ : IsClumped (phiAba (p₁ :: rest)) p₁ := by
      rw [hphi_p, isClumped_iff_exists_replicate]
      refine ⟨phiAba s₁ ++ phiAba s₂, [], 2, ?_, by simp, by simp⟩
      rw [List.mem_append, mem_phiAba, mem_phiAba, not_or]
      exact ⟨hp₁s₁, hp₁s₂⟩
    have hno_other_clumped : ∀ z ∈ p₁ :: rest, IsClumped (phiAba (p₁ :: rest)) z → z = p₁ := by
      intro z hz hclz
      by_contra hne
      let S2 : Finset A := {z, p₁}
      have hcard2 : S2.card = 2 := Finset.card_pair hne
      have hsub2 : S2 ⊆ (phiAba (p₁ :: rest)).toFinset.filter
          (fun y ↦ IsClumped (phiAba (p₁ :: rest)) y) := by
        intro y hy
        simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hy
        simp only [Finset.mem_filter, List.mem_toFinset, mem_phiAba]
        rcases hy with rfl | rfl
        · exact ⟨hz, hclz⟩
        · exact ⟨List.mem_cons_self, hcl_p₁⟩
      have hle2 := Finset.card_le_card hsub2
      rw [hcard2] at hle2
      change 2 ≤ clumpedCount (phiAba (p₁ :: rest)) at hle2
      omega
    have hs₁_nd : s₁.Nodup := by
      refine subchunk_nodup_of_clumped_bound hC0 hp_cnt2 hp_split hp₁s₁ fun z hzs₁ ↦ ?_
      by_cases hzs₂ : z ∈ s₂
      · exact Or.inr hzs₂
      · left
        intro hcl_z
        have hzp₁ : z ≠ p₁ := fun h ↦ hp₁s₁ (h ▸ hzs₁)
        have hz_post : z ∉ phiAba s₂ ++ [p₁, p₁] := by
          rw [List.mem_append, mem_phiAba, not_or]
          exact ⟨hzs₂, by simp [hzp₁]⟩
        have hcl_tot : IsClumped (phiAba (p₁ :: rest)) z := by
          have hassoc : phiAba (p₁ :: rest) = [] ++ phiAba s₁ ++ (phiAba s₂ ++ [p₁, p₁]) := by
            simp [hphi_p, List.append_assoc]
          rw [hassoc]
          exact isClumped_append_around_of_not_mem (by simp) hz_post hcl_z
        exact hzp₁ (hno_other_clumped z (hp_split ▸ by simp [hzs₁]) hcl_tot)
    have hs₂_nd : s₂.Nodup := by
      rw [List.nodup_iff_count_le_one]
      intro c
      by_cases hcs₂ : c ∈ s₂
      · have hcp₁ : c ≠ p₁ := fun h ↦ hp₁s₂ (h ▸ hcs₂)
        have hcnt_p : (p₁ :: rest).count c = 2 := hp_cnt2 c (hp_split ▸ by simp [hcs₂])
        have hcnt_sum : s₁.count c + s₂.count c = 2 :=
          (count_two_occ_split hp_split hcp₁).symm.trans hcnt_p
        by_contra hgt1
        have hs₂_c2 : s₂.count c = 2 := by omega
        have hs₁_c0 : s₁.count c = 0 := by omega
        have hcs₁_not : c ∉ s₁ := List.count_eq_zero.mp hs₁_c0
        by_cases hcl_s₂_c : IsClumped s₂ c
        · have hcl_p_c : IsClumped (p₁ :: rest) c := by
            rw [hp_split]
            have hpre : c ∉ [p₁] ++ s₁ ++ [p₁] := by simp [hcp₁, hcs₁_not]
            have h := isClumped_append_around_of_not_mem (post := ([] : List A))
              hpre (by simp) hcl_s₂_c
            simpa [List.append_assoc] using h
          have hpos : 0 < clumpedCount (p₁ :: rest) :=
            Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (hp_split ▸ by simp [hcs₂]), hcl_p_c⟩⟩
          omega
        · have hs₂_unsort : ¬ IsSorted s₂ := fun hs ↦ hcl_s₂_c (hs c hcs₂)
          obtain ⟨z, hz_eq, hz_mem, hz_not_cl⟩ :=
            exists_leftmostNonClumped_of_not_isSorted hs₂_unsort
          have hz_cl_phi : IsClumped (phiAba s₂) z := isClumped_phiAba_leftmostNonClumped hz_eq
          have hz_cnt2 : 2 ≤ s₂.count z := count_ge_two_of_not_isClumped hz_not_cl
          have hzp₁ : z ≠ p₁ := fun h ↦ hp₁s₂ (h ▸ hz_mem)
          have hz_p2 : (p₁ :: rest).count z = 2 := hp_cnt2 z (hp_split ▸ by simp [hz_mem])
          have hz_sum : s₁.count z + s₂.count z = 2 :=
            (count_two_occ_split hp_split hzp₁).symm.trans hz_p2
          have hzs₁_not : z ∉ s₁ := List.count_eq_zero.mp (by omega)
          have hcl_tot : IsClumped (phiAba (p₁ :: rest)) z := by
            rw [hphi_p]
            exact isClumped_append_around_of_not_mem
              (by rwa [mem_phiAba]) (by simp [hzp₁]) hz_cl_phi
          exact hzp₁ (hno_other_clumped z (hp_split ▸ by simp [hz_mem]) hcl_tot)
      · simp [List.count_eq_zero_of_not_mem hcs₂]
    have hmem_iff : ∀ c, c ≠ p₁ → c ∈ p₁ :: rest → c ∈ s₁ ∧ c ∈ s₂ := by
      intro c hcp₁ hcp
      have hc2 : s₁.count c + s₂.count c = 2 :=
        (count_two_occ_split hp_split hcp₁).symm.trans (hp_cnt2 c hcp)
      have h1 : s₁.count c ≤ 1 := List.nodup_iff_count_le_one.mp hs₁_nd c
      have h2 : s₂.count c ≤ 1 := List.nodup_iff_count_le_one.mp hs₂_nd c
      exact ⟨List.count_pos_iff.mp (by omega), List.count_pos_iff.mp (by omega)⟩
    have hs₁_fin : s₁.toFinset = (p₁ :: rest).toFinset.erase p₁ := by
      ext c
      simp only [List.mem_toFinset, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨fun hb ↦ hp₁s₁ (hb ▸ h), hp_split ▸ by simp [h]⟩,
        fun ⟨h1, h2⟩ ↦ (hmem_iff c h1 h2).1⟩
    have hs₂_fin : s₂.toFinset = (p₁ :: rest).toFinset.erase p₁ := by
      ext c
      simp only [List.mem_toFinset, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨fun hb ↦ hp₁s₂ (hb ▸ h), hp_split ▸ by simp [h]⟩,
        fun ⟨h1, h2⟩ ↦ (hmem_iff c h1 h2).2⟩
    let q := rev s₁ ++ rev s₂
    have hq_fin : q.toFinset = (p₁ :: rest).toFinset.erase p₁ := by
      rw [List.toFinset_append, toFinset_rev, toFinset_rev, hs₁_fin, hs₂_fin,
        Finset.union_idempotent]
    have hnum_q : numAlphabets q = N - 1 := by
      rw [numAlphabets_def]
      rw [hq_fin, Finset.card_erase_of_mem (List.mem_toFinset.mpr List.mem_cons_self)]
      rfl
    have hs₁_len : s₁.length = N - 1 := by
      rw [← List.toFinset_card_of_nodup hs₁_nd, hs₁_fin,
        Finset.card_erase_of_mem (List.mem_toFinset.mpr List.mem_cons_self)]
      rfl
    have hs₂_len : s₂.length = N - 1 := by
      rw [← List.toFinset_card_of_nodup hs₂_nd, hs₂_fin,
        Finset.card_erase_of_mem (List.mem_toFinset.mpr List.mem_cons_self)]
      rfl
    have hlen_q : q.length ≤ 2 * (N - 1) := by
      simp only [q, List.length_append, length_rev, hs₁_len, hs₂_len]
      omega
    have hp₁_not_q : p₁ ∉ q := by simp [q, rev_def, hp₁s₁, hp₁s₂]
    have hphi_eq_qx : phiAba (p₁ :: rest) = q ++ List.replicate 2 p₁ := by
      rw [hphi_p, phiAba_nodup hs₁_nd, phiAba_nodup hs₂_nd]
      rfl
    have hunsort_q : ¬ IsSorted (phiAbaIter ((N - 1) - 1) (q ++ List.replicate 2 p₁)) := by
      have hstep : phiAbaIter (N - 1) (p₁ :: rest) =
          phiAbaIter ((N - 1) - 1) (q ++ List.replicate 2 p₁) := by
        have hN1 : N - 1 = ((N - 1) - 1) + 1 := by omega
        conv_lhs => rw [hN1]
        rw [phiAbaIter_succ, hphi_eq_qx]
      rwa [← hstep]
    obtain ⟨hq_dbl, _⟩ :=
      (tail_unsorted_iff_double (by omega) (by omega) hnum_q hlen_q hp₁_not_q).mp hunsort_q
    have hq_take : q.take (N - 1) = rev s₁ := by
      have hr_len : (rev s₁).length = N - 1 := by simp [hs₁_len]
      simp [q, hr_len]
    rw [hq_take] at hq_dbl
    have hrev_eq : rev s₂ = rev s₁ := List.append_cancel_left hq_dbl
    have hs_eq : s₁ = s₂ := by
      rw [← rev_rev s₁, ← rev_rev s₂, hrev_eq]
    subst hs_eq
    have hp_dbl : p₁ :: rest = (p₁ :: s₁) ++ (p₁ :: s₁) := by
      simpa [List.append_assoc] using hp_split
    have htake_N : (p₁ :: rest).take N = p₁ :: s₁ := by
      have hlen_ps : (p₁ :: s₁).length = N := by
        simp only [List.length_cons, hs₁_len]
        omega
      rw [hp_dbl, ← hlen_ps, List.take_left]
    rw [htake_N]
    exact ⟨by simpa [wordPow_two] using hp_dbl, List.nodup_cons.mpr ⟨hp₁s₁, hs₁_nd⟩⟩

private theorem wordPow_two_getElem_inj {C : Type*} {l : List C} (hl : l.Nodup) {i j : ℕ}
    (hi : i < (wordPow l 2).length) (hj : j < (wordPow l 2).length) :
    (wordPow l 2)[i] = (wordPow l 2)[j] ↔
      (if i < l.length then i else i - l.length) =
        (if j < l.length then j else j - l.length) := by
  have hget : ∀ (m : ℕ) (hm : m < (wordPow l 2).length),
      (wordPow l 2)[m] = l[if m < l.length then m else m - l.length]'(by
        simp only [wordPow_two, List.length_append] at hm
        by_cases hlt : m < l.length
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]
          omega) := by
    intro m hm
    simp only [wordPow_two] at hm ⊢
    by_cases hlt : m < l.length
    · simp [hlt, List.getElem_append_left hlt]
    · simp [hlt, List.getElem_append_right (Nat.le_of_not_lt hlt)]
  rw [hget i hi, hget j hj, hl.getElem_inj_iff]

/-- Any two squares `wordPow u 2` and `wordPow v 2` of duplicate-free lists of equal length have
identical canonical restricted growth words. -/
theorem toRGW_wordPow_two_eq {B : Type*} [DecidableEq B] {u : List A} {v : List B}
    (hu : u.Nodup) (hv : v.Nodup) (hlen : u.length = v.length) :
    toRGW (wordPow u 2) = toRGW (wordPow v 2) := by
  have hlen2 : (wordPow u 2).length = (wordPow v 2).length := by simp [wordPow_two, hlen]
  refine toRGW_eq_of_sameKernel hlen2 fun i j hi hj ↦ ?_
  rw [wordPow_two_getElem_inj hu hi hj,
    wordPow_two_getElem_inj hv (hi.trans_eq hlen2) (hj.trans_eq hlen2), hlen]

omit [DecidableEq A] in
/-- Any two squares `wordPow u 2` and `wordPow v 2` of duplicate-free lists over `A` of equal
length are equivalent via `WordEquiv`. -/
theorem wordEquiv_wordPow_two_of_nodup {u v : List A}
    (hu : u.Nodup) (hv : v.Nodup) (hlen : u.length = v.length) :
    WordEquiv (wordPow u 2) (wordPow v 2) := by
  classical
  exact wordEquiv_iff_toRGW_eq.mpr (toRGW_wordPow_two_eq hu hv hlen)

/-- **Theorem 1.1** (`introduction.tex`, lines 166–168; `proofs.tex`, lines 8–14):
If $|p| \le 2N(p)$ for some $N(p) \ge 3$ and `p` is not sorted after applying
$\phi_{aba}^{N(p)-1}$, then `p` is equivalent to $(a_1 a_2 \cdots a_{N(p)})^2$. -/
theorem theorem_1_1 {p as : List A}
    (hN : 3 ≤ numAlphabets p) (hlen : p.length ≤ 2 * numAlphabets p)
    (hunsort : ¬ IsSorted (phiAbaIter (numAlphabets p - 1) p))
    (has_nodup : as.Nodup) (has_len : as.length = numAlphabets p) :
    WordEquiv p (wordPow as 2) := by
  obtain ⟨hp_eq, hp_nd⟩ := theorem_1_1_structural hN hlen hunsort
  have htake_len : (p.take (numAlphabets p)).length = as.length := by
    have hplen : numAlphabets p ≤ p.length := numAlphabets_le_length p
    rw [List.length_take_of_le hplen, has_len]
  rw [hp_eq]
  exact wordEquiv_wordPow_two_of_nodup hp_nd has_nodup htake_len

/-- Full biconditional form of **Theorem 1.1**: for $N(p) \ge 3$, $|p| \le 2N(p)$, and any
duplicate-free `as` of length $N(p)$, $\phi_{aba}^{N(p)-1}(p)$ is unsorted iff
`WordEquiv p (wordPow as 2)`. -/
theorem theorem_1_1_iff {p as : List A}
    (hN : 3 ≤ numAlphabets p) (hlen : p.length ≤ 2 * numAlphabets p)
    (has_nodup : as.Nodup) (has_len : as.length = numAlphabets p) :
    ¬ IsSorted (phiAbaIter (numAlphabets p - 1) p) ↔ WordEquiv p (wordPow as 2) := by
  refine ⟨fun h ↦ theorem_1_1 hN hlen h has_nodup has_len, fun heqv hsort ↦ ?_⟩
  have hsort_as : IsSorted (phiAbaIter (as.length - 1) (wordPow as 2)) := by
    rw [has_len]
    exact (isSorted_iff_of_wordEquiv (wordEquiv_phiAbaIter heqv _)).mp hsort
  exact not_isSorted_phiAbaIter_wordPow_two has_nodup (has_len ▸ hN) hsort_as

/-- Concrete `decide`-verified sharpness witness for **Theorem 1.1** at $N = 3$:
`[0, 1, 2, 0, 1, 2]` requires all $3$ sorts, whereas `[0, 1, 2, 0, 2, 1]` sorts in $2$ steps. -/
theorem theorem_1_1_witness_N3 :
    ¬ IsSorted (phiAbaIter 2 [0, 1, 2, 0, 1, 2]) ∧
      IsSorted (phiAbaIter 3 [0, 1, 2, 0, 1, 2]) ∧
      IsSorted (phiAbaIter 2 [0, 1, 2, 0, 2, 1]) := by
  decide

end XiaSharpnessAndInvariant

end Papers.arxiv_2403_05113
