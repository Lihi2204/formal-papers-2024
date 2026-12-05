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

public import Papers.arxiv_2403_05113.StackSort

/-!
# Clumping Monotonicity, Sorting Bounds, and Truncation Invariance

This module proves Corollaries 2.2 and 2.3 (`nutsandbolts.tex`, lines 13–21), Xia's Theorem 3.2
upper bound (`introduction.tex`, line 164), the low-$N$ sorting bound for $N(p) \le 2$, and
Proposition 3.1 (`proofs.tex`, lines 2–4):

* `clumped_persist_and_filter_phiAba`: clumped alphabets stay clumped under $\phi_{aba}$, and
  filtering out a clumped alphabet commutes with $\phi_{aba}$.
* **Corollary 2.2** (`corollary_2_2`): if `p` is not sorted, then
  $C(\phi_{aba}(p)) > C(p)$.
* `isSorted_phiAbaIter_numAlphabets`: $\phi_{aba}^{N(p)}(p)$ is always sorted.
* `isSorted_phiAbaIter_sub_one_of_numAlphabets_le_two`: if $N(p) \le 2$, then
  $\phi_{aba}^{N(p)-1}(p)$ is always sorted.
* **Corollary 2.3** (`corollary_2_3`): if `p` is not sorted by
  $\phi_{aba}^{N(p)-1}$, then $C(\phi_{aba}^i(p)) = i$ for all $0 \le i \le N(p)$.
* **Proposition 3.1** (`proposition_3_1`):
  $\mathrm{trunc}(\phi_{aba}(p)) = \mathrm{trunc}(\phi_{aba}(\mathrm{trunc}(p)))$.
-/

@[expose] public section

namespace Papers.arxiv_2403_05113

section ClumpingAndProposition31

variable {A : Type*} [DecidableEq A]

private theorem filter_ne_eq_self_of_not_mem {p : List A} {x : A} (hx : x ∉ p) :
    p.filter (· ≠ x) = p := by
  rw [List.filter_eq_self]
  intro y hy
  exact decide_eq_true (fun h : y = x ↦ hx (h ▸ hy))

omit [DecidableEq A] in
private theorem find?_congr_mem :
    ∀ (l : List A) {p q : A → Bool}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _, _, _ => rfl
  | x :: xs, p, q, h => by
    simp only [List.find?_cons, h x List.mem_cons_self]
    cases q x with
    | true => rfl
    | false => exact find?_congr_mem xs fun y hy ↦ h y (List.mem_cons_of_mem x hy)

/-- Clumped alphabets remain clumped after applying $\phi_{aba}$, and filtering out a clumped
alphabet commutes with $\phi_{aba}$. -/
theorem clumped_persist_and_filter_phiAba (p : List A) (x : A) (hx : IsClumped p x) :
    IsClumped (phiAba p) x ∧
      (phiAba p).filter (· ≠ x) = phiAba (p.filter (· ≠ x)) := by
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hxp : x ∈ p
    · cases p with
      | nil => cases hxp
      | cons a rest =>
        by_cases hax : a = x
        · subst hax
          obtain ⟨u, v, k, hxu, hxv, heq⟩ := isClumped_iff_exists_replicate.mp hx
          cases u with
          | nil =>
            simp only [List.nil_append] at heq
            rw [heq, phiAba_replicate_append k hxv]
            have hxv_phi : a ∉ phiAba v := by rwa [mem_phiAba]
            refine ⟨?_, ?_⟩
            · rw [isClumped_iff_exists_replicate]
              exact ⟨phiAba v, [], k, hxv_phi, by simp, by simp⟩
            · have hfilt_rep : (List.replicate k a).filter (· ≠ a) = [] := by
                rw [List.filter_eq_nil_iff]
                intro y hy
                simp [List.eq_of_mem_replicate hy]
              rw [List.filter_append, List.filter_append, hfilt_rep,
                filter_ne_eq_self_of_not_mem hxv_phi, filter_ne_eq_self_of_not_mem hxv]
              simp
          | cons u0 us =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact absurd (heq.1 ▸ List.mem_cons_self) hxu
        · obtain ⟨l₁, rest₁, hl₁, hhd, heq_lead⟩ := exists_leading_replicate (a := a) rest
          have hfilt_rep_a : ∀ m, (List.replicate m a).filter (· ≠ x) = List.replicate m a := by
            intro m
            refine filter_ne_eq_self_of_not_mem fun h ↦ ?_
            exact hax (List.eq_of_mem_replicate h).symm
          by_cases ha_rest₁ : a ∈ rest₁
          · obtain ⟨s₁, tail, hs₁, rfl⟩ := exists_first_split_of_mem ha_rest₁
            have hs₁_ne : s₁ ≠ [] := by
              intro hnil
              subst hnil
              exact hhd rfl
            have hs₁_pos : 0 < s₁.length := List.length_pos_of_ne_nil hs₁_ne
            have hlen_p : l₁ + s₁.length + 1 + tail.length = n := by
              have hl := congrArg List.length heq_lead
              simp only [List.length_cons, List.length_append, List.length_replicate] at hl hlen
              omega
            have hnot_both : ¬ (x ∈ s₁ ∧ x ∈ tail) := by
              rintro ⟨hxs₁, hxtail⟩
              obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem hxs₁
              obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem hxtail
              let w := a :: rest
              have hw_eq : w = List.replicate l₁ a ++ s₁ ++ (a :: tail) := by
                simpa [w, List.append_assoc] using heq_lead
              have hlen_w : w.length = l₁ + s₁.length + 1 + tail.length := by
                simp only [hw_eq, List.length_append, List.length_replicate, List.length_cons]
                omega
              let idx_i : Fin w.length := ⟨l₁ + i₁, by omega⟩
              let idx_j : Fin w.length := ⟨l₁ + s₁.length, by omega⟩
              let idx_k : Fin w.length := ⟨l₁ + s₁.length + 1 + i₂, by omega⟩
              have hij : idx_i < idx_j := by
                change l₁ + i₁ < l₁ + s₁.length
                omega
              have hjk : idx_j < idx_k := by
                change l₁ + s₁.length < l₁ + s₁.length + 1 + i₂
                omega
              have hi_val : w[idx_i.1] = x := by
                have hlt1 : l₁ + i₁ < (List.replicate l₁ a ++ s₁).length := by
                  simp
                  omega
                have hge1 : (List.replicate l₁ a).length ≤ l₁ + i₁ := by simp
                change (w)[l₁ + i₁]'_ = x
                simp only [hw_eq]
                rw [List.getElem_append_left hlt1, List.getElem_append_right hge1]
                simpa using hget₁
              have hk_val : w[idx_k.1] = x := by
                have hge1 : (List.replicate l₁ a ++ s₁).length ≤ l₁ + s₁.length + 1 + i₂ := by
                  simp
                  omega
                change (w)[l₁ + s₁.length + 1 + i₂]'_ = x
                simp only [hw_eq]
                rw [List.getElem_append_right hge1]
                have hsub : l₁ + s₁.length + 1 + i₂ - (l₁ + s₁.length) = i₂ + 1 := by omega
                simpa [List.length_append, List.length_replicate, hsub] using hget₂
              have hj_val : w[idx_j.1] = a := by
                have hge1 : (List.replicate l₁ a ++ s₁).length ≤ l₁ + s₁.length := by simp
                change (w)[l₁ + s₁.length]'_ = a
                simp only [hw_eq]
                rw [List.getElem_append_right hge1]
                have hsub : l₁ + s₁.length - (l₁ + s₁.length) = 0 := by omega
                simp [List.length_append, List.length_replicate, hsub]
              exact hax (hj_val.symm.trans (hx idx_i idx_j idx_k hij hjk hi_val hk_val))
            have hpeel : phiAba (a :: rest) =
                phiAba s₁ ++ phiAba (List.replicate (l₁ + 1) a ++ tail) := by
              rw [heq_lead, ← List.append_assoc]
              exact phiAba_peel_chunk hl₁ hs₁
            by_cases hxtail : x ∈ tail
            · have hxs₁_not : x ∉ s₁ := fun h ↦ hnot_both ⟨h, hxtail⟩
              have hcl_sub : IsClumped (List.replicate (l₁ + 1) a ++ tail) x := by
                obtain ⟨u, v, k, hxu, hxv, hrep⟩ := isClumped_iff_exists_replicate.mp hx
                rw [heq_lead] at hrep
                have hlen_pre : l₁ + s₁.length + 1 ≤ u.length := by
                  by_contra hlt_not
                  have hlt_u : u.length < l₁ + s₁.length + 1 := Nat.lt_of_not_ge hlt_not
                  have hk_pos : 0 < k := by
                    by_contra hk0
                    have hk_eq0 : k = 0 := by omega
                    subst hk_eq0
                    have hcnt0 : (a :: rest).count x = 0 := by
                      rw [heq_lead, hrep]
                      simp [List.count_append, List.count_eq_zero_of_not_mem hxu,
                        List.count_eq_zero_of_not_mem hxv]
                    have hpos_x : 0 < (a :: rest).count x := List.count_pos_iff.mpr hxp
                    omega
                  have hu_lt_tot :
                      u.length < (List.replicate l₁ a ++ (s₁ ++ a :: tail)).length := by
                    simp only [List.length_append, List.length_replicate, List.length_cons]
                    omega
                  have hget_x :
                      (List.replicate l₁ a ++ (s₁ ++ a :: tail))[u.length]'hu_lt_tot = x := by
                    simp only [hrep]
                    have hlt_uk : u.length < (u ++ List.replicate k x).length := by
                      simp
                      omega
                    rw [List.getElem_append_left hlt_uk,
                      List.getElem_append_right (le_refl u.length)]
                    simp
                  have hnot_pre : x ∉ List.replicate l₁ a ++ s₁ ++ [a] := by
                    rw [List.mem_append, List.mem_append, not_or, not_or]
                    refine ⟨⟨?_, hxs₁_not⟩, ?_⟩
                    · intro hmem
                      exact hax (List.eq_of_mem_replicate hmem).symm
                    · simp [Ne.symm hax]
                  have hmem_pre :
                      (List.replicate l₁ a ++ (s₁ ++ a :: tail))[u.length]'hu_lt_tot ∈
                        List.replicate l₁ a ++ s₁ ++ [a] := by
                    have hassoc : List.replicate l₁ a ++ (s₁ ++ a :: tail) =
                        (List.replicate l₁ a ++ s₁ ++ [a]) ++ tail := by
                      simp [List.append_assoc]
                    simp only [hassoc]
                    have hlt_p : u.length < (List.replicate l₁ a ++ s₁ ++ [a]).length := by
                      simp only [List.length_append, List.length_replicate, List.length_singleton]
                      omega
                    rw [List.getElem_append_left hlt_p]
                    exact List.getElem_mem hlt_p
                  exact hnot_pre (hget_x ▸ hmem_pre)
                let pre := List.replicate l₁ a ++ s₁ ++ [a]
                have hlen_pre_eq : pre.length = l₁ + s₁.length + 1 := by
                  simp only [pre, List.length_append, List.length_replicate, List.length_singleton]
                let u' := u.drop pre.length
                have htail_eq : tail = u' ++ List.replicate k x ++ v := by
                  have hassoc : pre ++ tail = u ++ List.replicate k x ++ v := by
                    simpa [pre, List.append_assoc] using hrep
                  have hdrop := congrArg (List.drop pre.length) hassoc
                  rw [List.drop_left] at hdrop
                  have hle_u : pre.length ≤ u.length := by omega
                  rw [List.append_assoc, List.drop_append_of_le_length hle_u] at hdrop
                  simpa [u', List.append_assoc] using hdrop
                rw [isClumped_iff_exists_replicate]
                refine ⟨List.replicate (l₁ + 1) a ++ u', v, k, ?_, hxv, ?_⟩
                · rw [List.mem_append, not_or]
                  refine ⟨?_, fun h ↦ hxu (List.mem_of_mem_drop h)⟩
                  intro hmem
                  exact hax (List.eq_of_mem_replicate hmem).symm
                · rw [htail_eq]
                  simp [List.append_assoc]
              have hlt_sub : (List.replicate (l₁ + 1) a ++ tail).length < n := by
                simp only [List.length_append, List.length_replicate]
                omega
              obtain ⟨hcl_r, hfilt_r⟩ :=
                ih (List.replicate (l₁ + 1) a ++ tail).length hlt_sub
                  (List.replicate (l₁ + 1) a ++ tail) hcl_sub rfl
              have hxs₁_phi : x ∉ phiAba s₁ := by rwa [mem_phiAba]
              refine ⟨?_, ?_⟩
              · rw [hpeel, isClumped_iff_exists_replicate]
                obtain ⟨u, v, k, hxu, hxv, hrep⟩ := isClumped_iff_exists_replicate.mp hcl_r
                exact ⟨phiAba s₁ ++ u, v, k, by simp [hxs₁_phi, hxu], hxv,
                  by simp [hrep, List.append_assoc]⟩
              · rw [hpeel, List.filter_append, filter_ne_eq_self_of_not_mem hxs₁_phi, hfilt_r]
                simp only [List.filter_append, hfilt_rep_a]
                rw [heq_lead]
                simp only [List.filter_append, List.filter_cons, hfilt_rep_a,
                  filter_ne_eq_self_of_not_mem hxs₁_not, hax, ne_eq, not_false_eq_true,
                  decide_true, ↓reduceIte]
                rw [← List.append_assoc, phiAba_peel_chunk hl₁ hs₁]
            · have hcl_s₁ : IsClumped s₁ x := by
                intro i j k hij hjk hi hk
                let w := a :: rest
                have hw_eq : w = List.replicate l₁ a ++ s₁ ++ (a :: tail) := by
                  simpa [w, List.append_assoc] using heq_lead
                have hlen_w : w.length = l₁ + s₁.length + 1 + tail.length := by
                  simp only [hw_eq, List.length_append, List.length_replicate, List.length_cons]
                  omega
                let i' : Fin w.length := ⟨l₁ + i.1, by
                  have hi2 := i.2
                  omega⟩
                let j' : Fin w.length := ⟨l₁ + j.1, by
                  have hj2 := j.2
                  omega⟩
                let k' : Fin w.length := ⟨l₁ + k.1, by
                  have hk2 := k.2
                  omega⟩
                have hij' : i' < j' := by
                  change l₁ + i.1 < l₁ + j.1
                  exact Nat.add_lt_add_left hij l₁
                have hjk' : j' < k' := by
                  change l₁ + j.1 < l₁ + k.1
                  exact Nat.add_lt_add_left hjk l₁
                have hget_s₁ : ∀ m : Fin s₁.length,
                    w[l₁ + m.1]'(by
                      have hm2 := m.2
                      omega) = s₁[m.1] := by
                  intro m
                  simp only [hw_eq]
                  have hlt1 : l₁ + m.1 < (List.replicate l₁ a ++ s₁).length := by
                    simp [m.2]
                  have hge1 : (List.replicate l₁ a).length ≤ l₁ + m.1 := by simp
                  rw [List.getElem_append_left hlt1, List.getElem_append_right hge1]
                  simp
                have hj_eq := hx i' j' k' hij' hjk'
                  ((hget_s₁ i).trans hi) ((hget_s₁ k).trans hk)
                exact (hget_s₁ j).symm.trans hj_eq
              have hlt_s₁ : s₁.length < n := by omega
              obtain ⟨hcl_l, hfilt_l⟩ := ih s₁.length hlt_s₁ s₁ hcl_s₁ rfl
              have hx_not_right : x ∉ List.replicate (l₁ + 1) a ++ tail := by
                rw [List.mem_append, not_or]
                exact ⟨fun h ↦ hax (List.eq_of_mem_replicate h).symm, hxtail⟩
              have hx_not_phir : x ∉ phiAba (List.replicate (l₁ + 1) a ++ tail) := by
                rwa [mem_phiAba]
              refine ⟨?_, ?_⟩
              · rw [hpeel, isClumped_iff_exists_replicate]
                obtain ⟨u, v, k, hxu, hxv, hrep⟩ := isClumped_iff_exists_replicate.mp hcl_l
                exact ⟨u, v ++ phiAba (List.replicate (l₁ + 1) a ++ tail), k, hxu,
                  by simp [hxv, hx_not_phir], by simp [hrep, List.append_assoc]⟩
              · have hs₁_filt_a : a ∉ s₁.filter (· ≠ x) := fun h ↦
                  hs₁ (List.mem_of_mem_filter h)
                rw [hpeel, List.filter_append, hfilt_l, filter_ne_eq_self_of_not_mem hx_not_phir,
                  heq_lead]
                simp only [List.filter_append, List.filter_cons, hfilt_rep_a,
                  filter_ne_eq_self_of_not_mem hxtail, hax, ne_eq, not_false_eq_true,
                  decide_true, ↓reduceIte]
                rw [← List.append_assoc, phiAba_peel_chunk hl₁ hs₁_filt_a]
          · have hlen_sum : l₁ + rest₁.length = n := by
              have hl := congrArg List.length heq_lead
              simp only [List.length_cons, List.length_append, List.length_replicate] at hl hlen
              omega
            have hlen_rest₁ : rest₁.length < n := by omega
            have hcl_rest₁ : IsClumped rest₁ x := by
              intro i j k hij hjk hi hk
              let w := a :: rest
              have hw_eq : w = List.replicate l₁ a ++ rest₁ := heq_lead
              have hlen_w : w.length = l₁ + rest₁.length := by
                simp [hw_eq]
              let i' : Fin w.length := ⟨l₁ + i.1, by
                have hi2 := i.2
                omega⟩
              let j' : Fin w.length := ⟨l₁ + j.1, by
                have hj2 := j.2
                omega⟩
              let k' : Fin w.length := ⟨l₁ + k.1, by
                have hk2 := k.2
                omega⟩
              have hij' : i' < j' := by
                change l₁ + i.1 < l₁ + j.1
                exact Nat.add_lt_add_left hij l₁
              have hjk' : j' < k' := by
                change l₁ + j.1 < l₁ + k.1
                exact Nat.add_lt_add_left hjk l₁
              have hget_r : ∀ m : Fin rest₁.length,
                  w[l₁ + m.1]'(by
                    have hm2 := m.2
                    omega) = rest₁[m.1] := by
                intro m
                simp only [hw_eq]
                have hge1 : (List.replicate l₁ a).length ≤ l₁ + m.1 := by simp
                rw [List.getElem_append_right hge1]
                simp
              have hj_eq := hx i' j' k' hij' hjk'
                ((hget_r i).trans hi) ((hget_r k).trans hk)
              exact (hget_r j).symm.trans hj_eq
            obtain ⟨hcl_r, hfilt_r⟩ := ih rest₁.length hlen_rest₁ rest₁ hcl_rest₁ rfl
            have hphi_eq : phiAba (a :: rest) = phiAba rest₁ ++ List.replicate l₁ a := by
              rw [heq_lead, phiAba_replicate_append l₁ ha_rest₁]
            have hx_not_rep : x ∉ List.replicate l₁ a := fun h ↦
              hax (List.eq_of_mem_replicate h).symm
            refine ⟨?_, ?_⟩
            · rw [hphi_eq, isClumped_iff_exists_replicate]
              obtain ⟨u, v, k, hxu, hxv, hrep⟩ := isClumped_iff_exists_replicate.mp hcl_r
              exact ⟨u, v ++ List.replicate l₁ a, k, hxu, by simp [hxv, hx_not_rep],
                by simp [hrep, List.append_assoc]⟩
            · have ha_filt : a ∉ rest₁.filter (· ≠ x) := fun h ↦
                ha_rest₁ (List.mem_of_mem_filter h)
              rw [hphi_eq, List.filter_append, hfilt_r, hfilt_rep_a, heq_lead, List.filter_append,
                hfilt_rep_a, phiAba_replicate_append l₁ ha_filt]
    · have hxp_phi : x ∉ phiAba p := by rwa [mem_phiAba]
      refine ⟨isClumped_of_not_mem hxp_phi, ?_⟩
      rw [filter_ne_eq_self_of_not_mem hxp_phi, filter_ne_eq_self_of_not_mem hxp]

theorem isClumped_phiAba_of_isClumped {p : List A} {x : A} (hx : IsClumped p x) :
    IsClumped (phiAba p) x :=
  (clumped_persist_and_filter_phiAba p x hx).1

theorem filter_ne_phiAba_of_isClumped {p : List A} {x : A} (hx : IsClumped p x) :
    (phiAba p).filter (· ≠ x) = phiAba (p.filter (· ≠ x)) :=
  (clumped_persist_and_filter_phiAba p x hx).2

theorem isClumped_phiAbaIter_of_isClumped {p : List A} {x : A} (t : ℕ) (hx : IsClumped p x) :
    IsClumped (phiAbaIter t p) x := by
  induction t generalizing p with
  | zero => exact hx
  | succ t ih =>
    rw [phiAbaIter_succ]
    exact ih (isClumped_phiAba_of_isClumped hx)

theorem filter_ne_phiAbaIter_of_isClumped {p : List A} {x : A} (t : ℕ) (hx : IsClumped p x) :
    (phiAbaIter t p).filter (· ≠ x) = phiAbaIter t (p.filter (· ≠ x)) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [phiAbaIter_succ, ih (isClumped_phiAba_of_isClumped hx),
      filter_ne_phiAba_of_isClumped hx, ← phiAbaIter_succ]

theorem IsSorted.phiAba {p : List A} (hp : IsSorted p) : IsSorted (phiAba p) := by
  intro a ha
  exact isClumped_phiAba_of_isClumped (hp a (mem_phiAba.mp ha))

theorem IsSorted.phiAbaIter {p : List A} (hp : IsSorted p) (t : ℕ) :
    IsSorted (phiAbaIter t p) := by
  induction t with
  | zero => exact hp
  | succ t ih =>
    rw [phiAbaIter_succ']
    exact ih.phiAba

/-- When `p` is not sorted, its leftmost non-clumped alphabet `nc(p)` becomes clumped in
`phiAba p` (`nutsandbolts.tex`, line 11). -/
theorem isClumped_phiAba_leftmostNonClumped {p : List A} {z : A}
    (hz : leftmostNonClumped p = some z) :
    IsClumped (phiAba p) z := by
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    cases p with
    | nil => simp [leftmostNonClumped_def] at hz
    | cons a rest =>
      by_cases hcl_a : IsClumped (a :: rest) a
      · obtain ⟨u, v, k, hau, hav, heq⟩ := isClumped_iff_exists_replicate.mp hcl_a
        cases u with
        | nil =>
          simp only [List.nil_append] at heq
          have hk_pos : 0 < k := by
            cases k with
            | zero =>
              simp only [List.replicate_zero, List.nil_append] at heq
              exact absurd (heq ▸ List.mem_cons_self) hav
            | succ m => exact Nat.succ_pos m
          have hlen_sum : k + v.length = n := by
            have hl := congrArg List.length heq
            simp only [List.length_cons, List.length_append, List.length_replicate] at hl hlen
            omega
          have hcl_rep : ∀ y ∈ List.replicate k a, IsClumped (a :: rest) y := by
            intro y hy
            have hya : y = a := List.eq_of_mem_replicate hy
            exact hya ▸ hcl_a
          have hcl_v_iff : ∀ y ∈ v, IsClumped (a :: rest) y ↔ IsClumped v y := by
            intro y hy
            have hya : y ≠ a := fun h ↦ hav (h ▸ hy)
            rw [isClumped_iff_exists_replicate, isClumped_iff_exists_replicate]
            refine ⟨?_, ?_⟩
            · rintro ⟨u₁, v₁, m, hyu₁, hyv₁, hrep₁⟩
              rw [heq] at hrep₁
              have hle_k : k ≤ u₁.length := by
                by_contra hlt_not
                have hlt : u₁.length < k := Nat.lt_of_not_ge hlt_not
                have hm_pos : 0 < m := by
                  by_contra hm0
                  have hm_z : m = 0 := by omega
                  subst hm_z
                  have hcnt : (List.replicate k a ++ v).count y = 0 := by
                    rw [hrep₁]
                    simp [List.count_append, List.count_eq_zero_of_not_mem hyu₁,
                      List.count_eq_zero_of_not_mem hyv₁]
                  have hpos_y : 0 < (List.replicate k a ++ v).count y :=
                    List.count_pos_iff.mpr (List.mem_append_right _ hy)
                  omega
                have hu1_lt : u₁.length < (List.replicate k a ++ v).length := by
                  simp
                  omega
                have hget_l : (List.replicate k a ++ v)[u₁.length]'hu1_lt = a := by
                  have hlt' : u₁.length < (List.replicate k a).length := by simpa using hlt
                  rw [List.getElem_append_left hlt']
                  simp
                have hget_r : (List.replicate k a ++ v)[u₁.length]'hu1_lt = y := by
                  simp only [hrep₁]
                  have hlt' : u₁.length < (u₁ ++ List.replicate m y).length := by
                    simp
                    omega
                  rw [List.getElem_append_left hlt', List.getElem_append_right (le_refl u₁.length)]
                  simp
                exact hya (hget_r.symm.trans hget_l)
              let rep_a := List.replicate k a
              have hrep_len : rep_a.length = k := List.length_replicate
              have hv_eq : v = u₁.drop k ++ List.replicate m y ++ v₁ := by
                have hrep₂ : rep_a ++ v = u₁ ++ List.replicate m y ++ v₁ := hrep₁
                have hdrop := congrArg (List.drop rep_a.length) hrep₂
                rw [List.drop_left] at hdrop
                have hle_u1 : rep_a.length ≤ u₁.length := by omega
                rw [List.append_assoc, List.drop_append_of_le_length hle_u1] at hdrop
                simpa [hrep_len, List.append_assoc] using hdrop
              exact ⟨u₁.drop k, v₁, m, fun h ↦ hyu₁ (List.mem_of_mem_drop h), hyv₁, hv_eq⟩
            · rintro ⟨u₁, v₁, m, hyu₁, hyv₁, rfl⟩
              refine ⟨List.replicate k a ++ u₁, v₁, m, ?_, hyv₁, ?_⟩
              · rw [List.mem_append, not_or]
                exact ⟨fun h ↦ hya (List.eq_of_mem_replicate h), hyu₁⟩
              · rw [heq]
                simp [List.append_assoc]
          have hfind_v : leftmostNonClumped v = some z := by
            rw [leftmostNonClumped_def] at hz ⊢
            have hz' := hz
            conv at hz' =>
              arg 1
              arg 2
              rw [heq]
            rw [List.find?_append] at hz'
            have hnone :
                (List.replicate k a).find?
                    (fun x ↦ !decide (IsClumped (a :: rest) x)) = none := by
              rw [List.find?_eq_none]
              intro x hx
              simp [hcl_rep x hx]
            rw [hnone, Option.none_or] at hz'
            have hcongr :
                v.find? (fun x ↦ !decide (IsClumped (a :: rest) x)) =
                  v.find? (fun x ↦ !decide (IsClumped v x)) :=
              find?_congr_mem v fun x hx ↦ by simp [hcl_v_iff x hx]
            rwa [← hcongr]
          have hlt_v : v.length < n := by omega
          have hcl_phiv : IsClumped (phiAba v) z := ih v.length hlt_v hfind_v rfl
          have hzv : z ∈ v := List.mem_of_find?_eq_some hfind_v
          have hza : z ≠ a := fun h ↦ hav (h ▸ hzv)
          rw [heq, phiAba_replicate_append k hav, isClumped_iff_exists_replicate]
          obtain ⟨u₁, v₁, m, hzu₁, hzv₁, hrep₁⟩ := isClumped_iff_exists_replicate.mp hcl_phiv
          refine ⟨u₁, v₁ ++ List.replicate k a, m, hzu₁, ?_, by simp [hrep₁, List.append_assoc]⟩
          rw [List.mem_append, not_or]
          exact ⟨hzv₁, fun h ↦ hza (List.eq_of_mem_replicate h)⟩
        | cons u0 us =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact absurd (heq.1 ▸ List.mem_cons_self) hau
      · have hza : z = a := by
          rw [leftmostNonClumped_def] at hz
          simp only [List.find?_cons, hcl_a, decide_false, Bool.not_false, Option.some.injEq] at hz
          exact hz.symm
        subst hza
        obtain ⟨pref, hapref, hpref⟩ := exists_phiAba_replicate_prefix z rest
        have h1 := hpref 1 Nat.one_pos
        simp only [List.replicate_one, List.singleton_append] at h1
        rw [h1, isClumped_iff_exists_replicate]
        exact ⟨pref, [], 1 + rest.count z, hapref, by simp, by simp⟩

/-- **Corollary 2.2** (Xia, `nutsandbolts.tex`, lines 13–15):
If `p` is not sorted, then $C(\phi_{aba}(p)) > C(p)$. -/
theorem corollary_2_2 {p : List A} (h : ¬ IsSorted p) :
    clumpedCount p < clumpedCount (phiAba p) := by
  obtain ⟨z, hz_eq, hz_mem, hz_not_cl⟩ := exists_leftmostNonClumped_of_not_isSorted h
  have hz_cl_phi : IsClumped (phiAba p) z := isClumped_phiAba_leftmostNonClumped hz_eq
  rw [clumpedCount_def]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨z, ?_, ?_⟩
    · simp only [Finset.mem_filter, List.mem_toFinset, mem_phiAba]
      exact ⟨hz_mem, hz_cl_phi⟩
    · simp only [Finset.mem_filter, List.mem_toFinset, not_and]
      exact fun _ ↦ hz_not_cl
  · intro x hx
    simp only [Finset.mem_filter, List.mem_toFinset, mem_phiAba] at hx ⊢
    exact ⟨hx.1, isClumped_phiAba_of_isClumped hx.2⟩

/-- **Xia's Theorem 3.2 (Upper Bound)** (`introduction.tex`, line 164):
Every set partition `p` is sorted after applying $\phi_{aba}^{N(p)}$. -/
theorem isSorted_phiAbaIter_numAlphabets (p : List A) :
    IsSorted (phiAbaIter (numAlphabets p) p) := by
  have hbound : ∀ t : ℕ, t ≤ numAlphabets p →
      IsSorted (phiAbaIter t p) ∨ t ≤ clumpedCount (phiAbaIter t p) := by
    intro t _
    induction t with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ t ih =>
      rcases ih (by omega) with hsort | hge
      · rw [phiAbaIter_succ']
        exact Or.inl hsort.phiAba
      · by_cases hsort_t : IsSorted (phiAbaIter t p)
        · rw [phiAbaIter_succ']
          exact Or.inl hsort_t.phiAba
        · right
          rw [phiAbaIter_succ']
          have hlt := corollary_2_2 hsort_t
          omega
  rcases hbound (numAlphabets p) (le_refl _) with hsort | hge
  · exact hsort
  · have hle : clumpedCount (phiAbaIter (numAlphabets p) p) ≤ numAlphabets p := by
      simpa using clumpedCount_le_numAlphabets (phiAbaIter (numAlphabets p) p)
    rw [isSorted_iff_clumpedCount_eq_numAlphabets, numAlphabets_phiAbaIter]
    omega

/-- Every set partition `p` with $N(p) \le 2$ is sorted after applying $\phi_{aba}^{N(p)-1}$,
explaining why $N(p) \ge 3$ is sharp in Theorem 1.1 and Theorem 1.2. -/
theorem isSorted_phiAbaIter_sub_one_of_numAlphabets_le_two {p : List A}
    (hN : numAlphabets p ≤ 2) :
    IsSorted (phiAbaIter (numAlphabets p - 1) p) := by
  by_cases hp : p = []
  · subst hp
    simp
  · cases hnum : numAlphabets p with
    | zero =>
      have hpos : 0 < numAlphabets p := Finset.card_pos.mpr (by
        cases p with
        | nil => exact absurd rfl hp
        | cons a xs => exact ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩)
      omega
    | succ k =>
      cases k with
      | zero =>
        simp only [Nat.sub_self, phiAbaIter_zero]
        intro a _ i j r _ _ hi _
        have ha_mem : a ∈ p.toFinset := List.mem_toFinset.mpr (hi ▸ List.getElem_mem i.2)
        have hj_mem : p[j.1] ∈ p.toFinset := List.mem_toFinset.mpr (List.getElem_mem j.2)
        have hcard1 : p.toFinset.card = 1 := hnum
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
        rw [hc] at ha_mem hj_mem
        rw [Finset.mem_singleton.mp hj_mem, Finset.mem_singleton.mp ha_mem]
      | succ k' =>
        have hk'0 : k' = 0 := by omega
        subst hk'0
        cases p with
        | nil => exact absurd rfl hp
        | cons a rest =>
          change IsSorted (phiAba (a :: rest))
          obtain ⟨pref, hapref, hpref⟩ := exists_phiAba_replicate_prefix a rest
          have h1 := hpref 1 Nat.one_pos
          simp only [List.replicate_one, List.singleton_append] at h1
          have hcard_le : pref.toFinset.card ≤ 1 := by
            have hsub : insert a pref.toFinset ⊆ (a :: rest).toFinset := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx_pref
              · exact List.mem_toFinset.mpr List.mem_cons_self
              · have hx_phi : x ∈ phiAba (a :: rest) := by
                  rw [h1]
                  exact List.mem_append_left _ (List.mem_toFinset.mp hx_pref)
                exact List.mem_toFinset.mpr (mem_phiAba.mp hx_phi)
            have hcard_ins : (insert a pref.toFinset).card = pref.toFinset.card + 1 :=
              Finset.card_insert_of_notMem (by simpa using hapref)
            have hle := Finset.card_le_card hsub
            have h2 : (a :: rest).toFinset.card = 2 := hnum
            omega
          rw [h1]
          intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx_pref | hx_rep
          · rw [isClumped_iff_exists_replicate]
            refine ⟨[], List.replicate (1 + rest.count a) a, pref.length, by simp, ?_, ?_⟩
            · intro hmem
              have hxa : x = a := List.eq_of_mem_replicate hmem
              exact hapref (hxa ▸ hx_pref)
            · simp only [List.nil_append]
              congr 1
              refine List.ext_getElem (by simp) fun idx hidx1 _ ↦ ?_
              have hx_t : x ∈ pref.toFinset := List.mem_toFinset.mpr hx_pref
              have hi_t : pref[idx] ∈ pref.toFinset :=
                List.mem_toFinset.mpr (List.getElem_mem hidx1)
              have hcard1 : pref.toFinset.card = 1 := by
                have hpos : 0 < pref.toFinset.card := Finset.card_pos.mpr ⟨x, hx_t⟩
                omega
              obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
              rw [hc] at hx_t hi_t
              simp [Finset.mem_singleton.mp hi_t, Finset.mem_singleton.mp hx_t]
          · have hxa : x = a := List.eq_of_mem_replicate hx_rep
            subst hxa
            rw [isClumped_iff_exists_replicate]
            exact ⟨pref, [], 1 + rest.count x, hapref, by simp, by simp⟩

/-- **Corollary 2.3** (`nutsandbolts.tex`, lines 19–21):
If `p` is not sorted by $\phi_{aba}^{N(p)-1}$, then $C(\phi_{aba}^i(p)) = i$ for all
$0 \le i \le N(p)$. -/
theorem corollary_2_3 {p : List A}
    (h : ¬ IsSorted (phiAbaIter (numAlphabets p - 1) p)) {i : ℕ} (hi : i ≤ numAlphabets p) :
    clumpedCount (phiAbaIter i p) = i := by
  have hN_ge3 : 3 ≤ numAlphabets p := by
    by_contra hlt
    exact h (isSorted_phiAbaIter_sub_one_of_numAlphabets_le_two (by omega))
  have hnot_sorted : ∀ j < numAlphabets p, ¬ IsSorted (phiAbaIter j p) := by
    intro j hj hsort
    have hrem : numAlphabets p - 1 = (numAlphabets p - 1 - j) + j := by omega
    rw [hrem, phiAbaIter_add] at h
    exact h (hsort.phiAbaIter _)
  have hlower : ∀ j ≤ numAlphabets p, j ≤ clumpedCount (phiAbaIter j p) := by
    intro j hj
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := corollary_2_2 (hnot_sorted j (by omega))
      rw [phiAbaIter_succ']
      omega
  have hgap : ∀ (j k : ℕ), j ≤ k → k ≤ numAlphabets p →
      clumpedCount (phiAbaIter j p) + (k - j) ≤ clumpedCount (phiAbaIter k p) := by
    intro j k hjk hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    induction d with
    | zero => simp
    | succ d ih =>
      have hd_le : j + d ≤ numAlphabets p := by omega
      have h1 := ih (Nat.le_add_right j d) hd_le
      have h2 := corollary_2_2 (hnot_sorted (j + d) (by omega))
      have hstep : phiAbaIter (j + (d + 1)) p = phiAba (phiAbaIter (j + d) p) := by
        rw [← Nat.add_assoc, phiAbaIter_succ']
      rw [hstep]
      omega
  have hlow_i : i ≤ clumpedCount (phiAbaIter i p) := hlower i hi
  have hup_N : clumpedCount (phiAbaIter (numAlphabets p) p) ≤ numAlphabets p := by
    simpa using clumpedCount_le_numAlphabets (phiAbaIter (numAlphabets p) p)
  have hstep_i := hgap i (numAlphabets p) hi (le_refl _)
  omega

/-- **Proposition 3.1** (`proofs.tex`, lines 2–4):
For every set-partition word `p`,
$\mathrm{trunc}(\phi_{aba}(p)) = \mathrm{trunc}(\phi_{aba}(\mathrm{trunc}(p)))$. -/
theorem proposition_3_1 (p : List A) :
    trunc (phiAba p) = trunc (phiAba (trunc p)) := by
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    cases p with
    | nil => rfl
    | cons a rest =>
      obtain ⟨l₁, rest₁, hl₁, hhd, heq_lead⟩ := exists_leading_replicate (a := a) rest
      have htrunc_lead : trunc (a :: rest) = a :: trunc rest₁ := by
        rw [heq_lead, ← trunc_append_trunc_left, trunc_replicate_pos hl₁, List.singleton_append]
        exact trunc_cons_of_head_ne hhd
      by_cases ha_rest₁ : a ∈ rest₁
      · obtain ⟨s₁, tail, hs₁, rfl⟩ := exists_first_split_of_mem ha_rest₁
        have hs₁_ne : s₁ ≠ [] := by
          intro hnil
          subst hnil
          exact hhd rfl
        have hs₁_pos : 0 < s₁.length := List.length_pos_of_ne_nil hs₁_ne
        have hlen_p : l₁ + s₁.length + 1 + tail.length = n := by
          have hl := congrArg List.length heq_lead
          simp only [List.length_cons, List.length_append, List.length_replicate] at hl hlen
          omega
        have hpeel_lhs : phiAba (a :: rest) =
            phiAba s₁ ++ phiAba (List.replicate (l₁ + 1) a ++ tail) := by
          rw [heq_lead, ← List.append_assoc]
          exact phiAba_peel_chunk hl₁ hs₁
        have hdisj_tr : ∀ x, s₁.getLast? = some x → (a :: tail).head? ≠ some x := by
          intro x hx hhead
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          exact hs₁ (List.mem_of_getLast? hx)
        have htrunc_split : trunc (s₁ ++ a :: tail) = trunc s₁ ++ trunc (a :: tail) :=
          trunc_append_of_disjoint_boundary s₁ (a :: tail) hdisj_tr
        cases htr_tail : trunc (a :: tail) with
        | nil =>
          exact absurd (trunc_eq_nil_iff.mp htr_tail) (List.cons_ne_nil a tail)
        | cons c ws =>
          have hac : a = c := by
            have hh := head_trunc (a := a) (xs := tail)
            rw [htr_tail] at hh
            exact (Option.some.inj hh).symm
          subst hac
          have hs₁_tr : a ∉ trunc s₁ := by rwa [mem_trunc]
          have hpeel_rhs :
              phiAba (trunc (a :: rest)) =
                phiAba (trunc s₁) ++ phiAba (List.replicate 2 a ++ ws) := by
            rw [htrunc_lead, htrunc_split, htr_tail]
            have hassoc : a :: (trunc s₁ ++ a :: ws) =
                List.replicate 1 a ++ trunc s₁ ++ (a :: ws) := rfl
            rw [hassoc]
            exact phiAba_peel_chunk Nat.one_pos hs₁_tr
          rw [hpeel_lhs, hpeel_rhs]
          apply trunc_append_congr
          · exact ih s₁.length (by omega) s₁ rfl
          · have hlt_r : (List.replicate (l₁ + 1) a ++ tail).length < n := by
              simp only [List.length_append, List.length_replicate]
              omega
            have ih_r := ih (List.replicate (l₁ + 1) a ++ tail).length hlt_r
              (List.replicate (l₁ + 1) a ++ tail) rfl
            have htr_r : trunc (List.replicate (l₁ + 1) a ++ tail) = a :: ws := by
              rw [← trunc_append_trunc_left, trunc_replicate_pos (by omega),
                List.singleton_append]
              exact htr_tail
            rw [htr_r] at ih_r
            rw [ih_r]
            obtain ⟨pref, _, hpref⟩ := exists_phiAba_replicate_prefix a ws
            have hp1 := hpref 1 Nat.one_pos
            have hp2 := hpref 2 (by omega)
            simp only [List.replicate_one, List.singleton_append] at hp1
            rw [hp1, hp2]
            exact trunc_append_congr rfl
              ((trunc_replicate_pos (by omega) a).trans
                (trunc_replicate_pos (by omega) a).symm)
      · have hlen_sum : l₁ + rest₁.length = n := by
          have hl := congrArg List.length heq_lead
          simp only [List.length_cons, List.length_append, List.length_replicate] at hl hlen
          omega
        have hlen_rest₁ : rest₁.length < n := by omega
        have ha_tr : a ∉ trunc rest₁ := by rwa [mem_trunc]
        have hlhs : phiAba (a :: rest) = phiAba rest₁ ++ List.replicate l₁ a := by
          rw [heq_lead, phiAba_replicate_append l₁ ha_rest₁]
        have hrhs : phiAba (trunc (a :: rest)) = phiAba (trunc rest₁) ++ [a] := by
          rw [htrunc_lead]
          have h1 : a :: trunc rest₁ = List.replicate 1 a ++ trunc rest₁ := rfl
          rw [h1, phiAba_replicate_append 1 ha_tr]
          rfl
        rw [hlhs, hrhs]
        exact trunc_append_congr (ih rest₁.length hlen_rest₁ rest₁ rfl)
          (trunc_replicate_pos hl₁ a)

/-- Iterated version of Proposition 3.1:
$\mathrm{trunc}(\phi_{aba}^t(p)) = \mathrm{trunc}(\phi_{aba}^t(\mathrm{trunc}(p)))$. -/
theorem trunc_phiAbaIter (t : ℕ) (p : List A) :
    trunc (phiAbaIter t p) = trunc (phiAbaIter t (trunc p)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [phiAbaIter_succ', phiAbaIter_succ', proposition_3_1, ih, ← proposition_3_1]

/-- Corollary of Proposition 3.1: `phiAbaIter t p` is sorted if and only if
`phiAbaIter t (trunc p)` is sorted. -/
theorem isSorted_phiAbaIter_trunc_iff (t : ℕ) (p : List A) :
    IsSorted (phiAbaIter t p) ↔ IsSorted (phiAbaIter t (trunc p)) := by
  rw [isSorted_iff_nodup_trunc, isSorted_iff_nodup_trunc, trunc_phiAbaIter]

end ClumpingAndProposition31

end Papers.arxiv_2403_05113
