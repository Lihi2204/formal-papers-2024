module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thierry Coquand, "The Regular Element Property in Constructive Mathematics", arXiv:2401.15671v1
(staged source dated 2024-01-28), https://arxiv.org/abs/2401.15671v1. Original paper copyright (c)
2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/
public import Papers.arxiv_2401_15671.Defs

/-!
# Constructive Regular Element Property via Open Induction

This module formalizes Thierry Coquand's constructive algorithm and termination proofs for
Kaplansky's regular element property over coherent, strongly discrete, inductively Noetherian
commutative rings (`main.tex`, Section 2).

## Main declarations

- **Well-foundedness of `OrthogonalPrec` and its independent-list corollary**:
  - `Ideal.forwardWF_orthogonalPrec`
  - `Ideal.exists_orthogonalPrec_isNonDecreasing_of_not_isIndependent`
  - `Ideal.exists_isIndependent_reflTransGen_orthogonalPrec`
  - `Ideal.not_exists_isIndependent_reflTransGen_int_zero`
- **Well-foundedness of `OrthogonalLexLt` on independent lists (open induction)**:
  - `Ideal.forwardWF_orthogonalLexLt_independent`
- **Constructive avoidance on an independent list**:
  - `Ideal.buildAvoidingElem`
  - `Ideal.exists_mem_ne_zero_mul_ne_zero_of_isIndependent`
- **Main constructive regular-element algorithm and existence theorems**:
  - `Ideal.regularElementConstructive`
  - `Ideal.exists_isRegular_mem_of_fg_constructive`
  - `Ideal.exists_isRegular_mem_of_span_constructive`
- **Concrete intended-domain witnesses**:
  - `Ideal.constructive_witness_int_prod_int`
  - `Ideal.constructive_witness_int_prod_zmod_six`
  - `Ideal.constructive_witness_int_prod_zmod_four`
  - `Ideal.constructive_corollary_wf1_step_witness_rat3`

## Source correspondence

Corresponds to Section 2 of `main.tex` (lines 307–436):

- `\label{wf1}` (lines 341–349): `Ideal.forwardWF_orthogonalPrec`.
- Corollary of `\label{wf1}` (lines 351–358):
  `Ideal.exists_orthogonalPrec_isNonDecreasing_of_not_isIndependent`,
  `Ideal.exists_isIndependent_reflTransGen_orthogonalPrec`, and the negative zero-entry check
  `Ideal.not_exists_isIndependent_reflTransGen_int_zero`.
- `\label{wf2}` (lines 364–412): `Ideal.forwardWF_orthogonalLexLt_independent` via point-free
  open induction on the subtree `M`.
- `\label{ind}` (lines 415–421): computable `Ideal.buildAvoidingElem` and general
  `Ideal.exists_mem_ne_zero_mul_ne_zero_of_isIndependent`.
- Main constructive algorithm and theorem (lines 425–436): `Ideal.regularElementConstructive`,
  `Ideal.exists_isRegular_mem_of_fg_constructive`, and
  `Ideal.exists_isRegular_mem_of_span_constructive`.
-/

@[expose] public section

namespace Papers.arxiv_2401_15671

namespace Ideal

/-! ### Helper lemmas for constructive finite decisions and well-foundedness -/

section Helpers

private theorem forwardWF_orthogonalIdeal_lt {R : Type*} [CommRing R]
    [TauCeti.IsCoherentRing R] [WellFoundedGT { I : Ideal R // I.FG }] :
    Relation.ForwardWF (fun v w : R ↦ orthogonalIdeal v < orthogonalIdeal w) := by
  rw [Relation.forwardWF_iff]
  exact InvImage.wf
    (fun v : R ↦ (⟨orthogonalIdeal v, orthogonalIdeal_fg v⟩ : { I : Ideal R // I.FG }))
    wellFounded_gt

private theorem isNonDecreasing_take {R : Type*} [CommSemiring R] {α : List R}
    (hα : IsNonDecreasing α) (n : ℕ) : IsNonDecreasing (α.take n) := by
  rw [isNonDecreasing_iff] at hα ⊢
  intro i j hij
  have hi : i.1 < α.length := Nat.lt_of_lt_of_le i.isLt (List.take_prefix n α).length_le
  have hj : j.1 < α.length := Nat.lt_of_lt_of_le j.isLt (List.take_prefix n α).length_le
  simp only [Fin.getElem_fin, List.getElem_take] at hij
  exact hα ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij

private theorem mem_finsetInf_iff {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → Ideal R) {x : R} :
    x ∈ s.inf f ↔ ∀ i ∈ s, x ∈ f i := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.inf_cons, Submodule.mem_inf, ih]
    simp [Finset.mem_cons, forall_eq_or_imp]

private theorem finsetInf_erase_eq_iInf {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (f : ι → Ideal R) (k : ι) :
    (Finset.univ.erase k).inf f = ⨅ (i : ι) (_ : i ≠ k), f i := by
  ext x
  rw [mem_finsetInf_iff]
  simp [Submodule.mem_iInf]

private theorem ideal_le_or_not_le {R : Type*} [CommRing R] [Ring.IsStronglyDiscrete R]
    {I J : Ideal R} (hI : I.FG) (hJ : J.FG) : I ≤ J ∨ ¬ I ≤ J := by
  obtain ⟨s, rfl⟩ := hI
  obtain ⟨t, rfl⟩ := hJ
  let : Decidable (_root_.Ideal.span (s : Set R) ≤ _root_.Ideal.span (t : Set R)) :=
    Ring.IsStronglyDiscrete.decidableSpanLE s t
  exact Decidable.em _

private theorem fin_forall_not_or_exists {n : ℕ} {P : Fin n → Prop}
    (hdec : ∀ k : Fin n, P k ∨ ¬ P k) :
    (∀ k : Fin n, ¬ P k) ∨ ∃ k : Fin n, P k := by
  induction n with
  | zero => exact Or.inl fun k ↦ Fin.elim0 k
  | succ n ih =>
    rcases hdec 0 with h0 | h0
    · exact Or.inr ⟨0, h0⟩
    · rcases ih (fun k ↦ hdec k.succ) with hrest | ⟨k, hk⟩
      · exact Or.inl fun k ↦ Fin.cases h0 hrest k
      · exact Or.inr ⟨k.succ, hk⟩

private theorem finset_forall_not_or_exists {ι : Type*}
    (s : Finset ι) {P : ι → Prop} (hdec : ∀ x ∈ s, P x ∨ ¬ P x) :
    (∀ x ∈ s, ¬ P x) ∨ ∃ x ∈ s, P x := by
  induction s using Finset.cons_induction_on with
  | empty => exact Or.inl fun _ hx ↦ (Finset.notMem_empty _ hx).elim
  | cons a s ha ih =>
    rcases hdec a (Finset.mem_cons_self a s) with hPa | hPa
    · exact Or.inr ⟨a, Finset.mem_cons_self a s, hPa⟩
    · rcases ih (fun x hx ↦ hdec x (Finset.mem_cons_of_mem hx)) with hrest | ⟨x, hx, hPx⟩
      · refine Or.inl fun x hx ↦ ?_
        rcases Finset.mem_cons.mp hx with rfl | hxs
        · exact hPa
        · exact hrest x hxs
      · exact Or.inr ⟨x, Finset.mem_cons_of_mem hx, hPx⟩

private theorem exists_mem_notMem_of_not_le {R : Type*} [CommRing R] [Ring.IsStronglyDiscrete R]
    {I J : Ideal R} (hI : I.FG) (hJ : J.FG) (hnle : ¬ I ≤ J) :
    ∃ x ∈ I, x ∉ J := by
  obtain ⟨s, rfl⟩ := hI
  obtain ⟨t, rfl⟩ := hJ
  have hdec : ∀ x ∈ s,
      x ∉ _root_.Ideal.span (t : Set R) ∨ ¬ (x ∉ _root_.Ideal.span (t : Set R)) := by
    intro x _
    let : Decidable (x ∈ _root_.Ideal.span (t : Set R)) :=
      Ring.IsStronglyDiscrete.decidableMemSpan t x
    rcases Decidable.em (x ∈ _root_.Ideal.span (t : Set R)) with hx | hx
    · exact Or.inr (not_not.mpr hx)
    · exact Or.inl hx
  rcases finset_forall_not_or_exists s hdec with hall | ⟨x, hx, hnx⟩
  · exfalso
    apply hnle
    rw [_root_.Ideal.span_le]
    intro x hx
    let : Decidable (x ∈ _root_.Ideal.span (t : Set R)) :=
      Ring.IsStronglyDiscrete.decidableMemSpan t x
    exact Decidable.byContradiction (hall x hx)
  · exact ⟨x, _root_.Ideal.subset_span hx, hnx⟩

private theorem fin_exists_to_exists_fun {R : Type*} {n : ℕ} {P : Fin n → R → Prop}
    (h : ∀ k : Fin n, ∃ x : R, P k x) :
    ∃ f : Fin n → R, ∀ k : Fin n, P k (f k) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun k ↦ Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨x₀, hx₀⟩ := h 0
    obtain ⟨f, hf⟩ := ih (fun k ↦ h k.succ)
    exact ⟨Fin.cons x₀ f, fun k ↦ Fin.cases hx₀ hf k⟩

private theorem isIndependent_or_not {R : Type*} [CommRing R] [TauCeti.IsCoherentRing R]
    [Ring.IsStronglyDiscrete R] (α : List R) :
    IsIndependent α ∨ ¬ IsIndependent α := by
  have hdec : ∀ k : Fin α.length,
      (Finset.univ.erase k).inf (fun i ↦ orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k] ∨
        ¬ (Finset.univ.erase k).inf (fun i ↦ orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k] :=
    fun k ↦ ideal_le_or_not_le
      (finsetInf_orthogonalIdeal_fg (Finset.univ.erase k) (fun i ↦ α[i]))
      (orthogonalIdeal_fg α[k])
  rcases fin_forall_not_or_exists hdec with hall | ⟨k, hk⟩
  · refine Or.inl ?_
    rw [isIndependent_iff]
    intro k
    rw [← finsetInf_erase_eq_iInf]
    exact hall k
  · refine Or.inr fun hind ↦ ?_
    rw [isIndependent_iff] at hind
    have hkd := hind k
    rw [← finsetInf_erase_eq_iInf] at hkd
    exact hkd hk

private theorem orthogonalLexLt_of_orthogonalLexLt_of_reflTransGen {R : Type*} [CommSemiring R]
    {α β γ : List R} (h₁ : OrthogonalLexLt α β)
    (h₂ : _root_.Relation.ReflTransGen OrthogonalPrec β γ) :
    OrthogonalLexLt α γ := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hstep ih => exact orthogonalLexLt_of_orthogonalLexLt_of_orthogonalPrec ih hstep

private theorem isRegular_zero_of_subsingleton {R : Type*} [CommRing R] [Subsingleton R] :
    IsRegular (0 : R) :=
  isRegular_iff_forall_mul_ne_zero.mpr fun v hv ↦ (hv (Subsingleton.elim v 0)).elim

end Helpers

/-! ### Lemma `wf1` and its independent-list corollary -/

section WF1

private theorem forwardAcc_orthogonalPrec_singleton {R : Type*} [CommRing R]
    [TauCeti.IsCoherentRing R] [WellFoundedGT { I : Ideal R // I.FG }] (v : R) :
    Relation.ForwardAcc (OrthogonalPrec (R := R)) [v] := by
  refine forwardWF_orthogonalIdeal_lt.induction
    (motive := fun w ↦ Relation.ForwardAcc (OrthogonalPrec (R := R)) [w]) (fun w ih ↦ ?_) v
  refine Relation.ForwardAcc.intro fun β hβ ↦ ?_
  rcases orthogonalPrec_cons_iff.mp hβ with ⟨w', hww', rfl⟩ | ⟨γ, hγ, _⟩
  · exact ih w' hww'
  · exact (not_orthogonalPrec_nil γ hγ).elim

private theorem forwardAcc_orthogonalPrec_cons {R : Type*} [CommRing R]
    [TauCeti.IsCoherentRing R] [WellFoundedGT { I : Ideal R // I.FG }] {α : List R}
    (hα : Relation.ForwardAcc (OrthogonalPrec (R := R)) α) (v : R) :
    Relation.ForwardAcc (OrthogonalPrec (R := R)) (v :: α) := by
  refine hα.induction
    (motive := fun α' ↦ Relation.ForwardAcc (OrthogonalPrec (R := R)) (v :: α'))
    (fun α' ih ↦ ?_)
  refine Relation.ForwardAcc.intro fun β hβ ↦ ?_
  rcases orthogonalPrec_cons_iff.mp hβ with ⟨w, _, rfl⟩ | ⟨γ, hγ, rfl⟩
  · exact forwardAcc_orthogonalPrec_singleton w
  · exact ih γ hγ

/-- Over a coherent commutative ring with well-founded strict inclusion on finitely generated
ideals, the improvement relation `Ideal.OrthogonalPrec` is forward well-founded. -/
theorem forwardWF_orthogonalPrec {R : Type*} [CommRing R] [TauCeti.IsCoherentRing R]
    [WellFoundedGT { I : Ideal R // I.FG }] :
    Relation.ForwardWF (OrthogonalPrec (R := R)) := by
  rw [Relation.forwardWF_iff_forall_forwardAcc]
  intro α
  induction α with
  | nil => exact Relation.ForwardAcc.intro fun β hβ ↦ (not_orthogonalPrec_nil β hβ).elim
  | cons v α ih => exact forwardAcc_orthogonalPrec_cons ih v

private theorem exists_minimal_inf_le {R : Type*} [CommRing R] [TauCeti.IsCoherentRing R]
    [Ring.IsStronglyDiscrete R] {α : List R} (k : Fin α.length)
    (hk : (Finset.univ.erase k).inf (fun i ↦ orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k]) :
    ∃ S : Finset (Fin α.length),
      S ⊆ Finset.univ.erase k ∧
      S.inf (fun i ↦ orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k] ∧
      ∀ j ∈ S, ¬ (S.erase j).inf (fun i ↦ orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k] := by
  suffices h : ∀ (n : ℕ) (S : Finset (Fin α.length)), S.card = n →
      S ⊆ Finset.univ.erase k →
      S.inf (fun i ↦ orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k] →
      ∃ T : Finset (Fin α.length),
        T ⊆ Finset.univ.erase k ∧
        T.inf (fun i ↦ orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k] ∧
        ∀ j ∈ T, ¬ (T.erase j).inf (fun i ↦ orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k] from
    h _ (Finset.univ.erase k) rfl Finset.Subset.rfl hk
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hsub hSle
    have hdec : ∀ j ∈ S,
        (S.erase j).inf (fun i ↦ orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k] ∨
          ¬ (S.erase j).inf (fun i ↦ orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k] :=
      fun j _ ↦ ideal_le_or_not_le
        (finsetInf_orthogonalIdeal_fg (S.erase j) (fun i ↦ α[i]))
        (orthogonalIdeal_fg α[k])
    rcases finset_forall_not_or_exists S hdec with hmin | ⟨j, hj, hjle⟩
    · exact ⟨S, hsub, hSle, hmin⟩
    · have hlt : (S.erase j).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hj
      exact ih (S.erase j).card hlt (S.erase j) rfl
        ((Finset.erase_subset j S).trans hsub) hjle

/-- Constructive improvement step: given a non-decreasing list `α` of nonzero elements in a
coherent, strongly discrete commutative ring that is not independent, there exists a non-decreasing
list `β` of nonzero elements with `Ideal.OrthogonalPrec α β`. -/
theorem exists_orthogonalPrec_isNonDecreasing_of_not_isIndependent {R : Type*} [CommRing R]
    [TauCeti.IsCoherentRing R] [Ring.IsStronglyDiscrete R] {α : List R}
    (hα_nz : ∀ v ∈ α, v ≠ 0) (hα_nd : IsNonDecreasing α) (hnot : ¬ IsIndependent α) :
    ∃ β : List R, (∀ v ∈ β, v ≠ 0) ∧ IsNonDecreasing β ∧ OrthogonalPrec α β := by
  have hdec : ∀ k : Fin α.length,
      (Finset.univ.erase k).inf (fun i ↦ orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k] ∨
        ¬ (Finset.univ.erase k).inf (fun i ↦ orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k] :=
    fun k ↦ ideal_le_or_not_le
      (finsetInf_orthogonalIdeal_fg (Finset.univ.erase k) (fun i ↦ α[i]))
      (orthogonalIdeal_fg α[k])
  obtain ⟨k, hk⟩ : ∃ k : Fin α.length,
      (Finset.univ.erase k).inf (fun i ↦ orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k] := by
    rcases fin_forall_not_or_exists hdec with hall | ⟨k, hk⟩
    · exfalso
      apply hnot
      rw [isIndependent_iff]
      intro k
      rw [← finsetInf_erase_eq_iInf]
      exact hall k
    · exact ⟨k, hk⟩
  obtain ⟨S, hSsub, hSle, hSmin⟩ := exists_minimal_inf_le k hk
  have hS_ne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exfalso
      rw [Finset.inf_empty, top_le_iff, orthogonalIdeal_eq_top_iff] at hSle
      exact hα_nz α[k] (List.getElem_mem k.isLt) hSle
    · exact hne
  have hS_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
  rcases Nat.eq_or_lt_of_le hS_pos with hcard1 | hcard2
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard1.symm
    have hj_mem : j ∈ Finset.univ.erase k := hSsub (Finset.mem_singleton_self j)
    have hjk_ne : j ≠ k := (Finset.mem_erase.mp hj_mem).1
    have hjk_le_ideal : orthogonalIdeal α[j] ≤ orthogonalIdeal α[k] := by
      simpa using hSle
    have hjk_fin : j ≤ k := hα_nd j k hjk_le_ideal
    have hjk_lt : j.1 < k.1 := lt_of_le_of_ne hjk_fin (fun heq ↦ hjk_ne (Fin.ext heq))
    have hkj_not_le : ¬ orthogonalIdeal α[k] ≤ orthogonalIdeal α[j] := fun hle ↦
      Nat.not_le_of_gt hjk_lt (hα_nd k j hle)
    have hideal_lt : orthogonalIdeal α[j] < orthogonalIdeal α[k] :=
      lt_of_le_not_ge hjk_le_ideal hkj_not_le
    let β : List R := α.take j.1 ++ [α[k.1]]
    refine ⟨β, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv_take | hv_sing
      · exact hα_nz v (List.mem_of_mem_take hv_take)
      · rw [List.mem_singleton.mp hv_sing]
        exact hα_nz α[k.1] (List.getElem_mem k.isLt)
    · refine isNonDecreasing_append_singleton (isNonDecreasing_take hα_nd j.1) fun w hw hkw ↦ ?_
      obtain ⟨i, hi_len, rfl⟩ := List.mem_iff_getElem.mp hw
      have hi_lt_j : i < j.1 := by
        rw [List.length_take] at hi_len
        exact lt_of_lt_of_le hi_len (Nat.min_le_left _ _)
      have hi_lt_α : i < α.length := lt_trans hi_lt_j j.isLt
      have htake_eq : (α.take j.1)[i] = α[i] := List.getElem_take
      rw [htake_eq] at hkw
      have hki : k ≤ ⟨i, hi_lt_α⟩ := hα_nd k ⟨i, hi_lt_α⟩ hkw
      exact Nat.not_le_of_gt (lt_trans hi_lt_j hjk_lt) hki
    · rw [orthogonalPrec_iff_indexed]
      have hj_le_α : j.1 ≤ α.length := le_of_lt j.isLt
      have hβ_len : β.length = j.1 + 1 := by
        simp [β, List.length_take]
      refine ⟨by omega, by omega, fun i hiβ hiα ↦ ?_, fun hβ0 hα0 ↦ ?_⟩
      · have hij : i < j.1 := by omega
        have hit : i < (α.take j.1).length := by
          rw [List.length_take, Nat.min_eq_left hj_le_α]
          exact hij
        have h1 : β[i] = (α.take j.1)[i] := List.getElem_append_left hit
        rw [h1, List.getElem_take]
      · have hidx : β.length - 1 = j.1 := by omega
        have hβ_last : β[j.1] = α[k.1] := by
          have hit : (α.take j.1).length = j.1 := by
            rw [List.length_take, Nat.min_eq_left hj_le_α]
          rw [List.getElem_append_right (by omega)]
          simp [hit]
        simp only [hidx]
        rw [hβ_last]
        exact hideal_lt
  · obtain ⟨j, hj⟩ := hS_ne
    let S' := S.erase j
    have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hj
    have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j', hj'⟩ := hS'_ne
    have hj'_mem_S : j' ∈ S := Finset.mem_of_mem_erase hj'
    have hj'_ne_j : j' ≠ j := (Finset.mem_erase.mp hj').1
    have hj_mem_erase' : j ∈ S.erase j' := Finset.mem_erase.mpr ⟨hj'_ne_j.symm, hj⟩
    have hj_not_le : ¬ orthogonalIdeal α[j] ≤ orthogonalIdeal α[k] := by
      intro hjle
      apply hSmin j' hj'_mem_S
      exact (Finset.inf_le hj_mem_erase').trans hjle
    have hS'_not_le : ¬ S'.inf (fun i ↦ orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k] :=
      hSmin j hj
    obtain ⟨u, hu_mem, hu_not⟩ := exists_mem_notMem_of_not_le
      (finsetInf_orthogonalIdeal_fg S' (fun i ↦ α[i])) (orthogonalIdeal_fg α[k]) hS'_not_le
    obtain ⟨y, hy_mem, hy_not⟩ := exists_mem_notMem_of_not_le
      (orthogonalIdeal_fg α[j]) (orthogonalIdeal_fg α[k]) hj_not_le
    have huy_mem_S : u * y ∈ S.inf (fun i ↦ orthogonalIdeal α[i]) := by
      rw [mem_finsetInf_iff]
      intro i hi
      rcases Decidable.em (i = j) with rfl | hij
      · exact _root_.Ideal.mul_mem_left _ u hy_mem
      · have hi' : i ∈ S' := Finset.mem_erase.mpr ⟨hij, hi⟩
        exact _root_.Ideal.mul_mem_right y _ (mem_finsetInf_iff S' _ |>.mp hu_mem i hi')
    have huy_mem_k : u * y ∈ orthogonalIdeal α[k] := hSle huy_mem_S
    let w : R := u * α[k]
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hu_not
      rw [mem_orthogonalIdeal_iff, mul_comm]
      exact hw0
    have hy_mem_w : y ∈ orthogonalIdeal w := by
      rw [mem_orthogonalIdeal_iff]
      have hkuy : α[k] * (u * y) = 0 := mem_orthogonalIdeal_iff.mp huy_mem_k
      calc
        w * y = (u * α[k]) * y := rfl
        _ = α[k] * (u * y) := by rw [mul_comm u α[k], mul_assoc]
        _ = 0 := hkuy
    have hkw_lt : orthogonalIdeal α[k] < orthogonalIdeal w := by
      refine lt_of_le_not_ge (orthogonalIdeal_le_mul_left u α[k]) fun hwk ↦ ?_
      exact hy_not (hwk hy_mem_w)
    let β : List R := α.take k.1 ++ [w]
    refine ⟨β, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv_take | hv_sing
      · exact hα_nz v (List.mem_of_mem_take hv_take)
      · rw [List.mem_singleton.mp hv_sing]
        exact hw_ne
    · refine isNonDecreasing_append_singleton (isNonDecreasing_take hα_nd k.1) fun v hv hwv ↦ ?_
      obtain ⟨i, hi_len, rfl⟩ := List.mem_iff_getElem.mp hv
      have hi_lt_k : i < k.1 := by
        rw [List.length_take] at hi_len
        exact lt_of_lt_of_le hi_len (Nat.min_le_left _ _)
      have hi_lt_α : i < α.length := lt_trans hi_lt_k k.isLt
      have htake_eq : (α.take k.1)[i] = α[i] := List.getElem_take
      rw [htake_eq] at hwv
      have hkv : orthogonalIdeal α[k] ≤ orthogonalIdeal α[i] := le_trans (le_of_lt hkw_lt) hwv
      have hki : k ≤ ⟨i, hi_lt_α⟩ := hα_nd k ⟨i, hi_lt_α⟩ hkv
      exact Nat.not_le_of_gt hi_lt_k hki
    · rw [orthogonalPrec_iff_indexed]
      have hk_le_α : k.1 ≤ α.length := le_of_lt k.isLt
      have hβ_len : β.length = k.1 + 1 := by
        simp [β, List.length_take]
      refine ⟨by omega, by omega, fun i hiβ hiα ↦ ?_, fun hβ0 hα0 ↦ ?_⟩
      · have hik : i < k.1 := by omega
        have hit : i < (α.take k.1).length := by
          rw [List.length_take, Nat.min_eq_left hk_le_α]
          exact hik
        have h1 : β[i] = (α.take k.1)[i] := List.getElem_append_left hit
        rw [h1, List.getElem_take]
      · have hidx : β.length - 1 = k.1 := by omega
        have hβ_last : β[k.1] = w := by
          have hit : (α.take k.1).length = k.1 := by
            rw [List.length_take, Nat.min_eq_left hk_le_α]
          rw [List.getElem_append_right (by omega)]
          simp [hit]
        simp only [hidx]
        rw [hβ_last]
        exact hkw_lt

/-- Constructive corollary of `Ideal.forwardWF_orthogonalPrec`: every non-decreasing list `α` of
nonzero elements in a coherent, strongly discrete, inductively Noetherian commutative ring can be
improved via `Relation.ReflTransGen Ideal.OrthogonalPrec` to an independent list `β`. -/
theorem exists_isIndependent_reflTransGen_orthogonalPrec {R : Type*} [CommRing R]
    [TauCeti.IsCoherentRing R] [Ring.IsStronglyDiscrete R]
    [WellFoundedGT { I : Ideal R // I.FG }] {α : List R}
    (hα_nz : ∀ v ∈ α, v ≠ 0) (hα_nd : IsNonDecreasing α) :
    ∃ β : List R, IsIndependent β ∧ _root_.Relation.ReflTransGen OrthogonalPrec α β := by
  refine forwardWF_orthogonalPrec.induction
    (motive := fun γ ↦ (∀ v ∈ γ, v ≠ 0) → IsNonDecreasing γ →
      ∃ β : List R, IsIndependent β ∧ _root_.Relation.ReflTransGen OrthogonalPrec γ β)
    (fun γ ih hγ_nz hγ_nd ↦ ?_) α hα_nz hα_nd
  rcases isIndependent_or_not γ with hγ_ind | hγ_not
  · exact ⟨γ, hγ_ind, _root_.Relation.ReflTransGen.refl⟩
  · obtain ⟨δ, hδ_nz, hδ_nd, hγδ⟩ :=
      exists_orthogonalPrec_isNonDecreasing_of_not_isIndependent hγ_nz hγ_nd hγ_not
    obtain ⟨β, hβ_ind, hδβ⟩ := ih δ hγδ hδ_nz hδ_nd
    exact ⟨β, hβ_ind, _root_.Relation.ReflTransGen.head hγδ hδβ⟩

/-- Negative check illustrating why nonzero entries are needed in
`Ideal.exists_isIndependent_reflTransGen_orthogonalPrec`: in `ℤ`, `[0]` is non-decreasing yet has
no independent `OrthogonalPrec`-chain successor. -/
theorem not_exists_isIndependent_reflTransGen_int_zero :
    IsNonDecreasing [(0 : ℤ)] ∧
      ¬ ∃ β : List ℤ,
        IsIndependent β ∧ _root_.Relation.ReflTransGen OrthogonalPrec [(0 : ℤ)] β := by
  refine ⟨isNonDecreasing_singleton (0 : ℤ), ?_⟩
  rintro ⟨β, hβ_ind, hchain⟩
  have hno_step : ∀ γ : List ℤ, ¬ OrthogonalPrec [(0 : ℤ)] γ := by
    intro γ hγ
    rcases orthogonalPrec_cons_iff.mp hγ with ⟨w, hlt, _⟩ | ⟨δ, hδ, _⟩
    · rw [orthogonalIdeal_zero] at hlt
      exact not_top_lt hlt
    · exact not_orthogonalPrec_nil δ hδ
  rcases _root_.Relation.ReflTransGen.cases_head hchain with rfl | ⟨γ, hγ, _⟩
  · exact (isIndependent_singleton_iff.mp hβ_ind) rfl
  · exact hno_step γ hγ

end WF1

/-! ### Lemma `wf2`: Open induction for `OrthogonalLexLt` on independent lists -/

section WF2

/-- Over a coherent commutative ring with well-founded strict inclusion on finitely generated
ideals, the lexicographic ordering `Ideal.OrthogonalLexLt` is forward well-founded on the subtype
of independent lists. -/
theorem forwardWF_orthogonalLexLt_independent {R : Type*} [CommRing R]
    [TauCeti.IsCoherentRing R] [WellFoundedGT { I : Ideal R // I.FG }] :
    Relation.ForwardWF
      (fun α β : { x : List R // IsIndependent x } ↦ OrthogonalLexLt α.1 β.1) := by
  let Lt : { x : List R // IsIndependent x } → { x : List R // IsIndependent x } → Prop :=
    fun α β ↦ OrthogonalLexLt α.1 β.1
  let M : { x : List R // IsIndependent x } → Prop :=
    fun α ↦ ∀ β : { x : List R // IsIndependent x },
      OrthogonalPrec α.1 β.1 → Relation.ForwardAcc Lt β
  let ConcatStep :
      { x : List R // IsIndependent x } → { x : List R // IsIndependent x } → Prop :=
    fun α β ↦ ∃ v : R, β.1 = α.1 ++ [v]
  have hConcatWF : Relation.ForwardWF ConcatStep := by
    rw [Relation.forwardWF_iff]
    refine Subrelation.wf (r := InvImage (· > ·)
        (fun α : { x : List R // IsIndependent x } ↦
          (⟨_root_.Ideal.span {x : R | x ∈ α.1}, span_list_fg α.1⟩ : { I : Ideal R // I.FG })))
      (fun {β α} hstep ↦ ?_) (InvImage.wf _ wellFounded_gt)
    obtain ⟨v, hv⟩ := hstep
    change _root_.Ideal.span {x : R | x ∈ α.1} < _root_.Ideal.span {x : R | x ∈ β.1}
    have hβ_ind : IsIndependent (α.1 ++ [v]) := hv ▸ β.2
    simpa [hv] using hβ_ind.span_lt_concat
  have hM_ind : ∀ α : { x : List R // IsIndependent x }, M α → Relation.ForwardAcc Lt α := by
    refine hConcatWF.induction
      (motive := fun α ↦ M α → Relation.ForwardAcc Lt α) (fun α ih_ext hαM ↦ ?_)
    have hacc_of_prefix : ∀ {δ : { x : List R // IsIndependent x }},
        Relation.ForwardAcc Lt δ → ∀ {γ : { x : List R // IsIndependent x }},
          δ.1 <+: γ.1 → Relation.ForwardAcc Lt γ := by
      intro δ hδ_acc γ hδγ
      rcases Nat.eq_or_lt_of_le hδγ.length_le with hlen | hlen
      · have heq : δ = γ := Subtype.ext (List.ext_getElem hlen fun i hi _ ↦ hδγ.getElem hi)
        exact heq ▸ hδ_acc
      · refine hδ_acc.inv (orthogonalLexLt_of_strictPrefix hδγ fun heq ↦ ?_)
        exact Nat.ne_of_lt hlen (congrArg List.length heq)
    have hconcat_acc : ∀ (v : R) (hαv : IsIndependent (α.1 ++ [v])),
        Relation.ForwardAcc Lt ⟨α.1 ++ [v], hαv⟩ := by
      refine forwardWF_orthogonalIdeal_lt.induction
        (motive := fun v ↦ ∀ hαv : IsIndependent (α.1 ++ [v]),
          Relation.ForwardAcc Lt ⟨α.1 ++ [v], hαv⟩)
        (fun v ih_v hαv ↦ ?_)
      refine ih_ext ⟨α.1 ++ [v], hαv⟩ ⟨v, rfl⟩ fun β hprec ↦ ?_
      rcases orthogonalPrec_append_singleton_iff.mp hprec with hαβ | ⟨w, hvw, hβ_eq⟩
      · exact hαM β hαβ
      · have hαw : IsIndependent (α.1 ++ [w]) := hβ_eq ▸ β.2
        have hβ_eq' : β = ⟨α.1 ++ [w], hαw⟩ := Subtype.ext hβ_eq
        exact hβ_eq' ▸ ih_v w hvw hαw
    refine Relation.ForwardAcc.intro fun γ hαγ ↦ ?_
    rcases orthogonalLexLt_iff.mp hαγ with ⟨δ, hαδ, hδγ⟩ | ⟨hαγ_pre, hαγ_ne⟩
    · have hδ_ind : IsIndependent δ := γ.2.prefix hδγ
      exact hacc_of_prefix (hαM ⟨δ, hδ_ind⟩ hαδ) hδγ
    · have hlen_lt : α.1.length < γ.1.length := by
        rcases Nat.eq_or_lt_of_le hαγ_pre.length_le with hlen | hlen
        · exfalso
          exact hαγ_ne (List.ext_getElem hlen fun i hi _ ↦ hαγ_pre.getElem hi)
        · exact hlen
      let v : R := γ.1[α.1.length]
      have hαv_pre : α.1 ++ [v] <+: γ.1 := by
        refine ⟨γ.1.drop (α.1.length + 1), ?_⟩
        refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
        · simp only [List.length_append, List.length_singleton, List.length_drop]
          omega
        · rcases Nat.lt_trichotomy i α.1.length with hi | rfl | hi
          · have hlt : i < (α.1 ++ [v]).length := by
              simp only [List.length_append, List.length_singleton]
              omega
            rw [List.getElem_append_left hlt, List.getElem_append_left hi, hαγ_pre.getElem hi]
          · have hlt : α.1.length < (α.1 ++ [v]).length := by simp
            rw [List.getElem_append_left hlt, List.getElem_append_right le_rfl]
            simp [v]
          · have hge : (α.1 ++ [v]).length ≤ i := by simp; omega
            rw [List.getElem_append_right hge]
            simp only [List.length_append, List.length_singleton, List.getElem_drop]
            congr 1
            omega
      have hαv_ind : IsIndependent (α.1 ++ [v]) := γ.2.prefix hαv_pre
      exact hacc_of_prefix (hconcat_acc v hαv_ind) hαv_pre
  have hnil_M : M ⟨[], isIndependent_nil⟩ := fun β hβ ↦
    (not_orthogonalPrec_nil β.1 hβ).elim
  have hnil_acc : Relation.ForwardAcc Lt ⟨[], isIndependent_nil⟩ :=
    hM_ind ⟨[], isIndependent_nil⟩ hnil_M
  rw [Relation.forwardWF_iff_forall_forwardAcc]
  intro α
  rcases Nat.eq_zero_or_pos α.1.length with hlen | hlen
  · have hα_nil : α.1 = [] := List.length_eq_zero_iff.mp hlen
    have hα_eq : α = ⟨[], isIndependent_nil⟩ := Subtype.ext hα_nil
    exact hα_eq ▸ hnil_acc
  · refine hnil_acc.inv (orthogonalLexLt_of_strictPrefix (List.nil_prefix (l := α.1)) fun hnil ↦ ?_)
    have h0 := congrArg List.length hnil
    simp at h0
    omega

end WF2

/-! ### Lemma `ind`: Constructive avoidance on an independent list -/

section Ind

/-- Computably constructs an element `a ∈ Ideal.span {x : R | x ∈ as}` such that `a ≠ 0` and
`a * α[i] ≠ 0` for every index `i` of `α`, given explicit dual witnesses `u k` witnessing
independence of `α`. -/
def buildAvoidingElem {R : Type*} [CommRing R] [Nontrivial R] [DecidableEq R]
    (as : List R) (hI : IsRegularIdeal (_root_.Ideal.span {x : R | x ∈ as}))
    (α : List R) (u : Fin α.length → R)
    (hu : ∀ k : Fin α.length, (∀ i : Fin α.length, i ≠ k → α[i] * u k = 0) ∧ α[k] * u k ≠ 0) :
    { a : R // a ∈ _root_.Ideal.span {x : R | x ∈ as} ∧ a ≠ 0 ∧
      ∀ i : Fin α.length, a * α[i] ≠ 0 } :=
  if hlen : α.length = 0 then
    match hfind : as.find? (fun x : R ↦ decide (x ≠ 0)) with
    | some x =>
      have hdec : decide (x ≠ 0) = true :=
        List.find?_some (p := fun y : R ↦ decide (y ≠ 0)) hfind
      ⟨x, _root_.Ideal.subset_span (List.mem_of_find?_eq_some hfind),
        of_decide_eq_true hdec,
        fun i ↦ Fin.elim0 (hlen ▸ i)⟩
    | none =>
      False.elim (by
        obtain ⟨x, hx, h1x⟩ := isRegularIdeal_span_iff.mp hI (1 : R) one_ne_zero
        have hx0 : x ≠ 0 := by simpa using h1x
        exact absurd (decide_eq_true hx0) (List.find?_eq_none.mp hfind x hx))
  else
    let pick (k : Fin α.length) : { x : R // x ∈ as ∧ (α[k] * u k) * x ≠ 0 } :=
      match hfind : as.find? (fun x : R ↦ decide ((α[k] * u k) * x ≠ 0)) with
      | some x =>
        have hdec : decide ((α[k] * u k) * x ≠ 0) = true :=
          List.find?_some (p := fun y : R ↦ decide ((α[k] * u k) * y ≠ 0)) hfind
        ⟨x, List.mem_of_find?_eq_some hfind, of_decide_eq_true hdec⟩
      | none =>
        False.elim (by
          obtain ⟨x, hx, hne⟩ := isRegularIdeal_span_iff.mp hI (α[k] * u k) (hu k).2
          exact absurd (decide_eq_true hne) (List.find?_eq_none.mp hfind x hx))
    let a : R := ∑ k : Fin α.length, u k * (pick k).1
    have ha_mem : a ∈ _root_.Ideal.span {x : R | x ∈ as} :=
      _root_.Ideal.sum_mem _ fun k _ ↦
        _root_.Ideal.mul_mem_left _ (u k) (_root_.Ideal.subset_span (pick k).2.1)
    have ha_mul : ∀ j : Fin α.length, a * α[j] ≠ 0 := by
      intro j
      have hsum : a * α[j] = (α[j] * u j) * (pick j).1 := by
        calc
          a * α[j] = ∑ k : Fin α.length, (u k * (pick k).1) * α[j] := by
            simp only [a, Finset.sum_mul]
          _ = ∑ k : Fin α.length, (α[j] * u k) * (pick k).1 :=
            Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (α[j] * u j) * (pick j).1 := by
            refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hj_univ ↦ ?_)
            · rw [(hu k).1 j hkj.symm, zero_mul]
            · exact (hj_univ (Finset.mem_univ j)).elim
      rw [hsum]
      exact (pick j).2.2
    have ha_ne : a ≠ 0 := by
      intro ha0
      have hpos : 0 < α.length := Nat.pos_of_ne_zero hlen
      have h0 := ha_mul ⟨0, hpos⟩
      rw [ha0, zero_mul] at h0
      exact h0 rfl
    ⟨a, ha_mem, ha_ne, ha_mul⟩

/-- Over any nontrivial commutative ring, if `I` is a regular ideal and `α` is an independent
list, there exists `a ∈ I` with `a ≠ 0` and `a * v ≠ 0` for all `v ∈ α`. -/
theorem exists_mem_ne_zero_mul_ne_zero_of_isIndependent {R : Type*} [CommRing R] [Nontrivial R]
    {I : Ideal R} (hI : IsRegularIdeal I) {α : List R} (hα : IsIndependent α) :
    ∃ a ∈ I, a ≠ 0 ∧ ∀ v ∈ α, a * v ≠ 0 := by
  rcases Nat.eq_zero_or_pos α.length with hlen | hpos
  · obtain ⟨a, haI, h1a⟩ := hI 1 one_ne_zero
    have ha0 : a ≠ 0 := by simpa using h1a
    refine ⟨a, haI, ha0, fun v hv ↦ ?_⟩
    have hnil : α = [] := List.length_eq_zero_iff.mp hlen
    subst hnil
    cases hv
  · obtain ⟨u, hu⟩ := fin_exists_to_exists_fun (isIndependent_iff_exists.mp hα)
    have hb_exists : ∀ k : Fin α.length, ∃ b : R, b ∈ I ∧ (α[k] * u k) * b ≠ 0 := fun k ↦
      hI (α[k] * u k) (hu k).2
    obtain ⟨b, hb⟩ := fin_exists_to_exists_fun hb_exists
    let a : R := ∑ k : Fin α.length, u k * b k
    have ha_mem : a ∈ I :=
      _root_.Ideal.sum_mem I fun k _ ↦ _root_.Ideal.mul_mem_left I (u k) (hb k).1
    have ha_mul_fin : ∀ j : Fin α.length, a * α[j] ≠ 0 := by
      intro j
      have hsum : a * α[j] = (α[j] * u j) * b j := by
        calc
          a * α[j] = ∑ k : Fin α.length, (u k * b k) * α[j] := by
            simp only [a, Finset.sum_mul]
          _ = ∑ k : Fin α.length, (α[j] * u k) * b k :=
            Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (α[j] * u j) * b j := by
            refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hj_univ ↦ ?_)
            · rw [(hu k).1 j hkj.symm, zero_mul]
            · exact (hj_univ (Finset.mem_univ j)).elim
      rw [hsum]
      exact (hb j).2
    have ha_ne : a ≠ 0 := by
      intro ha0
      have h0 := ha_mul_fin ⟨0, hpos⟩
      rw [ha0, zero_mul] at h0
      exact h0 rfl
    refine ⟨a, ha_mem, ha_ne, fun v hv ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ha_mul_fin ⟨j, hj⟩

end Ind

end Ideal

end Papers.arxiv_2401_15671

end

/-! ### Main constructive regular-element algorithm and theorem -/

public section

namespace Papers.arxiv_2401_15671

namespace Ideal

section MainConstructive

private theorem exists_mem_ne_zero_mul_ne_zero_of_isIndependent_finset {R : Type*}
    [CommRing R] [Nontrivial R] {s : Finset R}
    (hs : IsRegularIdeal (_root_.Ideal.span (s : Set R))) {α : List R} (hα : IsIndependent α) :
    ∃ a ∈ _root_.Ideal.span (s : Set R), a ≠ 0 ∧ ∀ v ∈ α, a * v ≠ 0 := by
  rcases Nat.eq_zero_or_pos α.length with hlen | hpos
  · obtain ⟨a, has, h1a⟩ := isRegularIdeal_iff_finset.mp hs 1 one_ne_zero
    have ha0 : a ≠ 0 := by simpa using h1a
    refine ⟨a, _root_.Ideal.subset_span has, ha0, fun v hv ↦ ?_⟩
    have hnil : α = [] := List.length_eq_zero_iff.mp hlen
    subst hnil
    cases hv
  · obtain ⟨u, hu⟩ := fin_exists_to_exists_fun (isIndependent_iff_exists.mp hα)
    have hb_exists : ∀ k : Fin α.length, ∃ b : R, b ∈ s ∧ (α[k] * u k) * b ≠ 0 := fun k ↦
      isRegularIdeal_iff_finset.mp hs (α[k] * u k) (hu k).2
    obtain ⟨b, hb⟩ := fin_exists_to_exists_fun hb_exists
    let a : R := ∑ k : Fin α.length, u k * b k
    have ha_mem : a ∈ _root_.Ideal.span (s : Set R) :=
      _root_.Ideal.sum_mem _ fun k _ ↦
        _root_.Ideal.mul_mem_left _ (u k) (_root_.Ideal.subset_span (hb k).1)
    have ha_mul_fin : ∀ j : Fin α.length, a * α[j] ≠ 0 := by
      intro j
      have hsum : a * α[j] = (α[j] * u j) * b j := by
        calc
          a * α[j] = ∑ k : Fin α.length, (u k * b k) * α[j] := by
            simp only [a, Finset.sum_mul]
          _ = ∑ k : Fin α.length, (α[j] * u k) * b k :=
            Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (α[j] * u j) * b j := by
            refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hj_univ ↦ ?_)
            · rw [(hu k).1 j hkj.symm, zero_mul]
            · exact (hj_univ (Finset.mem_univ j)).elim
      rw [hsum]
      exact (hb j).2
    have ha_ne : a ≠ 0 := by
      intro ha0
      have h0 := ha_mul_fin ⟨0, hpos⟩
      rw [ha0, zero_mul] at h0
      exact h0 rfl
    refine ⟨a, ha_mem, ha_ne, fun v hv ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ha_mul_fin ⟨j, hj⟩

private theorem exists_isIndependent_orthogonalLexLt_of_mem_orthogonalIdeal
    {R : Type*} [CommRing R] [TauCeti.IsCoherentRing R] [Ring.IsStronglyDiscrete R]
    [WellFoundedGT { I : Ideal R // I.FG }] {α : List R} (hα : IsIndependent α) {u v : R}
    (havoid : ∀ w ∈ α, u * w ≠ 0) (hv_mem : v ∈ orthogonalIdeal u) (hv_nz : v ≠ 0) :
    ∃ β : List R, IsIndependent β ∧ OrthogonalLexLt α β := by
  have hnd : IsNonDecreasing (α ++ [v]) := by
    refine isNonDecreasing_append_singleton (isNonDecreasing_of_isIndependent hα)
      fun w hw hvw ↦ ?_
    have hu_in_v : u ∈ orthogonalIdeal v :=
      mem_orthogonalIdeal_iff.mpr (by rw [mul_comm, mem_orthogonalIdeal_iff.mp hv_mem])
    exact havoid w hw (by rw [mul_comm]; exact mem_orthogonalIdeal_iff.mp (hvw hu_in_v))
  have hnz : ∀ w ∈ α ++ [v], w ≠ 0 := by
    intro w hw
    rcases List.mem_append.mp hw with hwα | hwv
    · exact hα.ne_zero hwα
    · rw [List.mem_singleton.mp hwv]
      exact hv_nz
  obtain ⟨β, hβ_ind, hβ_chain⟩ := exists_isIndependent_reflTransGen_orthogonalPrec hnz hnd
  exact ⟨β, hβ_ind, orthogonalLexLt_of_orthogonalLexLt_of_reflTransGen
    (orthogonalLexLt_append_singleton α v) hβ_chain⟩

/-- Constructs a regular element `a ∈ I` for any finitely generated regular ideal `I` in a
coherent, strongly discrete, inductively Noetherian commutative ring, by recursion along
`Ideal.forwardWF_orthogonalLexLt_independent` starting from `[]`. -/
noncomputable def regularElementConstructive {R : Type*} [CommRing R]
    [TauCeti.IsCoherentRing R] [Ring.IsStronglyDiscrete R]
    [WellFoundedGT { I : Ideal R // I.FG }] {I : Ideal R}
    (hIfg : I.FG) (hIreg : IsRegularIdeal I) :
    { a : R // a ∈ I ∧ IsRegular a } :=
  let : DecidableEq R := Ring.IsStronglyDiscrete.decidableEq
  if h10 : (1 : R) = 0 then
    have hsub : Subsingleton R := subsingleton_of_zero_eq_one h10.symm
    ⟨0, I.zero_mem, isRegular_zero_of_subsingleton⟩
  else
    have hnt : Nontrivial R := ⟨⟨1, 0, h10⟩⟩
    let gen : Finset R := Classical.choose hIfg
    let hgen : _root_.Ideal.span (gen : Set R) = I := Classical.choose_spec hIfg
    let hgen_reg : IsRegularIdeal (_root_.Ideal.span (gen : Set R)) := hgen ▸ hIreg
    (forwardWF_orthogonalLexLt_independent (R := R)).fix
      (motive := fun _ ↦ { a : R // a ∈ I ∧ IsRegular a })
      (fun α ih ↦
        let hex := exists_mem_ne_zero_mul_ne_zero_of_isIndependent_finset hgen_reg α.2
        let u : R := Classical.choose hex
        let hu_spec := Classical.choose_spec hex
        let hu_mem : u ∈ I := hgen ▸ hu_spec.1
        let hu_avoid : ∀ w ∈ α.1, u * w ≠ 0 := hu_spec.2.2
        let hs_ex := orthogonalIdeal_fg u
        let s : Finset R := Classical.choose hs_ex
        let hs : _root_.Ideal.span (s : Set R) = orthogonalIdeal u := Classical.choose_spec hs_ex
        if hzero : ∀ v ∈ s, v = 0 then
          have hbot : orthogonalIdeal u = ⊥ := by
            rw [← hs, _root_.Ideal.span_eq_bot]
            exact hzero
          ⟨u, hu_mem, isRegular_iff_orthogonalIdeal_eq_bot.mpr hbot⟩
        else
          let hv_ex : ∃ v ∈ s, v ≠ 0 := by
            rcases finset_forall_not_or_exists s
              (fun v _ ↦ Decidable.em (v ≠ 0)) with hall | hfound
            · exfalso
              apply hzero
              intro v hv
              exact Decidable.byContradiction (hall v hv)
            · exact hfound
          let v : R := Classical.choose hv_ex
          let hv_spec := Classical.choose_spec hv_ex
          let hv_mem_orth : v ∈ orthogonalIdeal u := hs ▸ _root_.Ideal.subset_span hv_spec.1
          let hβ_ex := exists_isIndependent_orthogonalLexLt_of_mem_orthogonalIdeal
            α.2 hu_avoid hv_mem_orth hv_spec.2
          ih ⟨Classical.choose hβ_ex, (Classical.choose_spec hβ_ex).1⟩
            (Classical.choose_spec hβ_ex).2)
      ⟨[], isIndependent_nil⟩

/-- Constructive regular element property for finite-span regular ideals `Ideal.span (s : Set R)`
in a coherent, strongly discrete, inductively Noetherian commutative ring. -/
theorem exists_isRegular_mem_of_span_constructive {R : Type*} [CommRing R]
    [TauCeti.IsCoherentRing R] [Ring.IsStronglyDiscrete R]
    [WellFoundedGT { I : Ideal R // I.FG }] {s : Finset R}
    (hs : IsRegularIdeal (_root_.Ideal.span (s : Set R))) :
    ∃ a ∈ _root_.Ideal.span (s : Set R), IsRegular a := by
  let : DecidableEq R := Ring.IsStronglyDiscrete.decidableEq
  rcases Decidable.em ((1 : R) = 0) with h10 | h10
  · have hsub : Subsingleton R := subsingleton_of_zero_eq_one h10.symm
    exact ⟨0, _root_.Ideal.zero_mem _, isRegular_zero_of_subsingleton⟩
  · have hnt : Nontrivial R := ⟨⟨1, 0, h10⟩⟩
    refine (forwardWF_orthogonalLexLt_independent (R := R)).induction
      (motive := fun _ ↦ ∃ a ∈ _root_.Ideal.span (s : Set R), IsRegular a)
      (fun α ih ↦ ?_) ⟨[], isIndependent_nil⟩
    obtain ⟨u, hu_mem, _, hu_avoid⟩ :=
      exists_mem_ne_zero_mul_ne_zero_of_isIndependent_finset hs α.2
    obtain ⟨t, ht⟩ := orthogonalIdeal_fg u
    have hdec : ∀ v ∈ t, v ≠ 0 ∨ ¬ (v ≠ 0) := fun v _ ↦ Decidable.em (v ≠ 0)
    rcases finset_forall_not_or_exists t hdec with hall | ⟨v, hv_mem_t, hv_nz⟩
    · refine ⟨u, hu_mem, isRegular_iff_orthogonalIdeal_eq_bot.mpr ?_⟩
      rw [← ht, _root_.Ideal.span_eq_bot]
      exact fun v hv ↦ Decidable.byContradiction (hall v hv)
    · have hv_mem_orth : v ∈ orthogonalIdeal u := ht ▸ _root_.Ideal.subset_span hv_mem_t
      obtain ⟨β, hβ_ind, hlex⟩ := exists_isIndependent_orthogonalLexLt_of_mem_orthogonalIdeal
        α.2 hu_avoid hv_mem_orth hv_nz
      exact ih ⟨β, hβ_ind⟩ hlex

/-- Constructive regular element property for finitely generated regular ideals: every finitely
generated regular ideal in a coherent, strongly discrete, inductively Noetherian commutative ring
contains a regular element. -/
theorem exists_isRegular_mem_of_fg_constructive {R : Type*} [CommRing R]
    [TauCeti.IsCoherentRing R] [Ring.IsStronglyDiscrete R]
    [WellFoundedGT { I : Ideal R // I.FG }] {I : Ideal R}
    (hIfg : I.FG) (hIreg : IsRegularIdeal I) :
    ∃ a ∈ I, IsRegular a := by
  obtain ⟨s, rfl⟩ := hIfg
  exact exists_isRegular_mem_of_span_constructive hIreg

end MainConstructive

/-! ### Concrete intended-domain witnesses -/

section Witnesses

/-- Intended-domain non-domain witness on `ℤ × ℤ`: `I = Ideal.span {(2, 0), (0, 3)}` is regular,
neither generator is regular, `(2, 3) ∈ I` is regular, and
`Ideal.exists_isRegular_mem_of_fg_constructive` yields a regular element in `I`. -/
theorem constructive_witness_int_prod_int :
    let I : Ideal (ℤ × ℤ) := _root_.Ideal.span {((2 : ℤ), (0 : ℤ)), ((0 : ℤ), (3 : ℤ))}
    IsRegularIdeal I ∧
      ¬ IsRegular ((2 : ℤ), (0 : ℤ)) ∧
      ¬ IsRegular ((0 : ℤ), (3 : ℤ)) ∧
      ((2 : ℤ), (3 : ℤ)) ∈ I ∧
      IsRegular ((2 : ℤ), (3 : ℤ)) ∧
      ∃ a ∈ I, IsRegular a := by
  intro I
  have hIreg : IsRegularIdeal I := by
    rw [isRegularIdeal_span_iff]
    rintro ⟨v₁, v₂⟩ hv
    by_cases hv1 : v₁ = 0
    · have hv2 : v₂ ≠ 0 := fun h ↦ hv (_root_.Prod.ext hv1 h)
      refine ⟨(0, 3), by simp, fun hmul ↦ hv2 ?_⟩
      have h2 : v₂ * 3 = 0 := congrArg _root_.Prod.snd hmul
      omega
    · refine ⟨(2, 0), by simp, fun hmul ↦ hv1 ?_⟩
      have h1 : v₁ * 2 = 0 := congrArg _root_.Prod.fst hmul
      omega
  have hnot1 : ¬ IsRegular ((2 : ℤ), (0 : ℤ)) := by
    rw [isRegular_iff_forall_mul_ne_zero]
    intro h
    exact h (0, 1) (by decide) (by decide)
  have hnot2 : ¬ IsRegular ((0 : ℤ), (3 : ℤ)) := by
    rw [isRegular_iff_forall_mul_ne_zero]
    intro h
    exact h (1, 0) (by decide) (by decide)
  have hmem : ((2 : ℤ), (3 : ℤ)) ∈ I := by
    have h1 : ((2 : ℤ), (0 : ℤ)) ∈ I := _root_.Ideal.subset_span (by simp)
    have h2 : ((0 : ℤ), (3 : ℤ)) ∈ I := _root_.Ideal.subset_span (by simp)
    simpa using I.add_mem h1 h2
  have hreg23 : IsRegular ((2 : ℤ), (3 : ℤ)) := by
    rw [isRegular_iff_forall_mul_ne_zero]
    rintro ⟨v₁, v₂⟩ hv hmul
    have h1 : 2 * v₁ = 0 := congrArg _root_.Prod.fst hmul
    have h2 : 3 * v₂ = 0 := congrArg _root_.Prod.snd hmul
    exact hv (_root_.Prod.ext (show v₁ = 0 by omega) (show v₂ = 0 by omega))
  have hfg : I.FG := ⟨{((2 : ℤ), (0 : ℤ)), ((0 : ℤ), (3 : ℤ))}, by simp [I]⟩
  have hcoh : TauCeti.IsCoherentRing (ℤ × ℤ) :=
    Ring.isCoherentRing_stronglyDiscrete_wellFoundedGT_witnesses.2.1.1
  have hwf : WellFoundedGT { J : Ideal (ℤ × ℤ) // J.FG } :=
    Ring.isCoherentRing_stronglyDiscrete_wellFoundedGT_witnesses.2.1.2.2
  exact ⟨hIreg, hnot1, hnot2, hmem, hreg23,
    @exists_isRegular_mem_of_fg_constructive _ _ hcoh _ hwf I hfg hIreg⟩

/-- Intended-domain zero-divisor-rich witness on `ℤ × ZMod 6`: `I = Ideal.span {(2, 2), (0, 3)}`
is regular, neither generator is regular, and `(2, 5) ∈ I` is a non-unit regular element. -/
theorem constructive_witness_int_prod_zmod_six :
    let I : Ideal (ℤ × ZMod 6) :=
      _root_.Ideal.span {((2 : ℤ), (2 : ZMod 6)), ((0 : ℤ), (3 : ZMod 6))}
    IsRegularIdeal I ∧
      ¬ IsRegular ((2 : ℤ), (2 : ZMod 6)) ∧
      ¬ IsRegular ((0 : ℤ), (3 : ZMod 6)) ∧
      ((2 : ℤ), (5 : ZMod 6)) ∈ I ∧
      ¬ IsUnit ((2 : ℤ), (5 : ZMod 6)) ∧
      IsRegular ((2 : ℤ), (5 : ZMod 6)) ∧
      ∃ a ∈ I, IsRegular a := by
  intro I
  have hIreg : IsRegularIdeal I := by
    rw [isRegularIdeal_span_iff]
    rintro ⟨v₁, v₂⟩ hv
    by_cases hv1 : v₁ = 0
    · have hv2 : v₂ ≠ 0 := fun h ↦ hv (_root_.Prod.ext hv1 h)
      by_cases h2 : v₂ * 2 = 0
      · refine ⟨(0, 3), by simp, fun hmul ↦ hv2 ?_⟩
        have h3 : v₂ * 3 = 0 := congrArg _root_.Prod.snd hmul
        have hsub : (3 : ZMod 6) - 2 = 1 := by decide
        calc
          v₂ = v₂ * ((3 : ZMod 6) - 2) := by rw [hsub, mul_one]
          _ = v₂ * 3 - v₂ * 2 := by ring
          _ = 0 := by rw [h3, h2, sub_self]
      · exact ⟨(2, 2), by simp, fun hmul ↦ h2 (congrArg _root_.Prod.snd hmul)⟩
    · refine ⟨(2, 2), by simp, fun hmul ↦ hv1 ?_⟩
      have h1 : v₁ * 2 = 0 := congrArg _root_.Prod.fst hmul
      omega
  have hnot1 : ¬ IsRegular ((2 : ℤ), (2 : ZMod 6)) := by
    rw [isRegular_iff_forall_mul_ne_zero]
    intro h
    exact h (0, 3) (by decide) (by decide)
  have hnot2 : ¬ IsRegular ((0 : ℤ), (3 : ZMod 6)) := by
    rw [isRegular_iff_forall_mul_ne_zero]
    intro h
    exact h (1, 0) (by decide) (by decide)
  have hmem : ((2 : ℤ), (5 : ZMod 6)) ∈ I := by
    have h1 : ((2 : ℤ), (2 : ZMod 6)) ∈ I := _root_.Ideal.subset_span (by simp)
    have h2 : ((0 : ℤ), (3 : ZMod 6)) ∈ I := _root_.Ideal.subset_span (by simp)
    simpa [show (2 : ZMod 6) + 3 = 5 from by decide] using I.add_mem h1 h2
  have hnonunit : ¬ IsUnit ((2 : ℤ), (5 : ZMod 6)) := by
    intro hu
    have hu1 : IsUnit (2 : ℤ) := hu.map (RingHom.fst ℤ (ZMod 6))
    rw [_root_.Int.isUnit_iff] at hu1
    omega
  have hreg25 : IsRegular ((2 : ℤ), (5 : ZMod 6)) := by
    rw [isRegular_iff_forall_mul_ne_zero]
    rintro ⟨v₁, v₂⟩ hv hmul
    have h1 : 2 * v₁ = 0 := congrArg _root_.Prod.fst hmul
    have h2 : (5 : ZMod 6) * v₂ = 0 := congrArg _root_.Prod.snd hmul
    have hv1 : v₁ = 0 := by omega
    have h55 : (5 : ZMod 6) * 5 = 1 := by decide
    have hv2 : v₂ = 0 := by
      calc
        v₂ = (5 * 5 : ZMod 6) * v₂ := by rw [h55, one_mul]
        _ = 5 * ((5 : ZMod 6) * v₂) := by ring
        _ = 0 := by rw [h2, mul_zero]
    exact hv (_root_.Prod.ext hv1 hv2)
  have hfg : I.FG := ⟨{((2 : ℤ), (2 : ZMod 6)), ((0 : ℤ), (3 : ZMod 6))}, by simp [I]⟩
  have hcoh : TauCeti.IsCoherentRing (ℤ × ZMod 6) :=
    Ring.isCoherentRing_stronglyDiscrete_wellFoundedGT_witnesses.1.1
  have hwf : WellFoundedGT { J : Ideal (ℤ × ZMod 6) // J.FG } :=
    Ring.isCoherentRing_stronglyDiscrete_wellFoundedGT_witnesses.1.2.2
  exact ⟨hIreg, hnot1, hnot2, hmem, hnonunit, hreg25,
    @exists_isRegular_mem_of_fg_constructive _ _ hcoh _ hwf I hfg hIreg⟩

/-- Intended-domain non-reduced witness on `ℤ × ZMod 4`: `I = Ideal.span {(2, 2), (0, 1)}` is
regular, `(2, 3) ∈ I` is regular, and `exists_isRegular_mem_of_fg_constructive` yields a regular
element in `I`. -/
theorem constructive_witness_int_prod_zmod_four :
    let I : Ideal (ℤ × ZMod 4) :=
      _root_.Ideal.span {((2 : ℤ), (2 : ZMod 4)), ((0 : ℤ), (1 : ZMod 4))}
    ((0 : ℤ), (2 : ZMod 4)) ≠ 0 ∧
      ((0 : ℤ), (2 : ZMod 4)) ^ 2 = 0 ∧
      IsRegularIdeal I ∧
      ((2 : ℤ), (3 : ZMod 4)) ∈ I ∧
      IsRegular ((2 : ℤ), (3 : ZMod 4)) ∧
      ∃ a ∈ I, IsRegular a := by
  intro I
  have hnil_ne : ((0 : ℤ), (2 : ZMod 4)) ≠ 0 := by decide
  have hnil_sq : ((0 : ℤ), (2 : ZMod 4)) ^ 2 = 0 := by decide
  have hIreg : IsRegularIdeal I := by
    rw [isRegularIdeal_span_iff]
    rintro ⟨v₁, v₂⟩ hv
    by_cases hv1 : v₁ = 0
    · have hv2 : v₂ ≠ 0 := fun h ↦ hv (_root_.Prod.ext hv1 h)
      refine ⟨(0, 1), by simp, fun hmul ↦ hv2 ?_⟩
      simpa using congrArg _root_.Prod.snd hmul
    · refine ⟨(2, 2), by simp, fun hmul ↦ hv1 ?_⟩
      have h1 : v₁ * 2 = 0 := congrArg _root_.Prod.fst hmul
      omega
  have hmem : ((2 : ℤ), (3 : ZMod 4)) ∈ I := by
    have h1 : ((2 : ℤ), (2 : ZMod 4)) ∈ I := _root_.Ideal.subset_span (by simp)
    have h2 : ((0 : ℤ), (1 : ZMod 4)) ∈ I := _root_.Ideal.subset_span (by simp)
    simpa [show (2 : ZMod 4) + 1 = 3 from by decide] using I.add_mem h1 h2
  have hreg23 : IsRegular ((2 : ℤ), (3 : ZMod 4)) := by
    rw [isRegular_iff_forall_mul_ne_zero]
    rintro ⟨v₁, v₂⟩ hv hmul
    have h1 : 2 * v₁ = 0 := congrArg _root_.Prod.fst hmul
    have h2 : (3 : ZMod 4) * v₂ = 0 := congrArg _root_.Prod.snd hmul
    have hv1 : v₁ = 0 := by omega
    have h33 : (3 : ZMod 4) * 3 = 1 := by decide
    have hv2 : v₂ = 0 := by
      calc
        v₂ = (3 * 3 : ZMod 4) * v₂ := by rw [h33, one_mul]
        _ = 3 * ((3 : ZMod 4) * v₂) := by ring
        _ = 0 := by rw [h2, mul_zero]
    exact hv (_root_.Prod.ext hv1 hv2)
  have hfg : I.FG := ⟨{((2 : ℤ), (2 : ZMod 4)), ((0 : ℤ), (1 : ZMod 4))}, by simp [I]⟩
  have hcoh : TauCeti.IsCoherentRing (ℤ × ZMod 4) :=
    Ring.isCoherentRing_stronglyDiscrete_wellFoundedGT_witnesses.2.2.1.1
  have hwf : WellFoundedGT { J : Ideal (ℤ × ZMod 4) // J.FG } :=
    Ring.isCoherentRing_stronglyDiscrete_wellFoundedGT_witnesses.2.2.1.2.2
  exact ⟨hnil_ne, hnil_sq, hIreg, hmem, hreg23,
    @exists_isRegular_mem_of_fg_constructive _ _ hcoh _ hwf I hfg hIreg⟩

/-- Intended-domain corollary witness on `ℚ × ℚ × ℚ`:
`α = [(0, 1, 1), (1, 0, 1), (1, 1, 0)]` has all entries nonzero, is non-decreasing, is not
independent, and improves via `Ideal.OrthogonalPrec` (and via
`Ideal.exists_isIndependent_reflTransGen_orthogonalPrec`) to an independent list. -/
theorem constructive_corollary_wf1_step_witness_rat3 :
    let α : List (ℚ × ℚ × ℚ) := [(0, 1, 1), (1, 0, 1), (1, 1, 0)]
    (∀ v ∈ α, v ≠ 0) ∧
      IsNonDecreasing α ∧
      ¬ IsIndependent α ∧
      (∃ β : List (ℚ × ℚ × ℚ), IsIndependent β ∧ OrthogonalPrec α β) ∧
      (∃ β : List (ℚ × ℚ × ℚ),
        IsIndependent β ∧ _root_.Relation.ReflTransGen OrthogonalPrec α β) := by
  intro α
  have hnz : ∀ v ∈ α, v ≠ 0 := by
    intro v hv
    simp only [α, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp [_root_.Prod.ext_iff]
  have hnd : IsNonDecreasing α := by
    rw [isNonDecreasing_iff]
    intro i j hij
    have not_le_of_witness :
        ∀ (u v w : ℚ × ℚ × ℚ), u * w = 0 → v * w ≠ 0 → ¬ orthogonalIdeal u ≤ orthogonalIdeal v :=
      fun _ _ w hu hw hle ↦
        hw (mem_orthogonalIdeal_iff.mp (hle (mem_orthogonalIdeal_iff.mpr hu)))
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact (not_le_of_witness _ _ ((1 : ℚ), (0 : ℚ), (0 : ℚ))
        (by simp [α]) (by simp [α, _root_.Prod.ext_iff]) hij).elim
    · exact (not_le_of_witness _ _ ((1 : ℚ), (0 : ℚ), (0 : ℚ))
        (by simp [α]) (by simp [α, _root_.Prod.ext_iff]) hij).elim
    · exact (not_le_of_witness _ _ ((0 : ℚ), (1 : ℚ), (0 : ℚ))
        (by simp [α]) (by simp [α, _root_.Prod.ext_iff]) hij).elim
    · exact le_rfl
    · exact (not_le_of_witness _ _ ((0 : ℚ), (1 : ℚ), (0 : ℚ))
        (by simp [α]) (by simp [α, _root_.Prod.ext_iff]) hij).elim
    · exact (not_le_of_witness _ _ ((0 : ℚ), (0 : ℚ), (1 : ℚ))
        (by simp [α]) (by simp [α, _root_.Prod.ext_iff]) hij).elim
    · exact (not_le_of_witness _ _ ((0 : ℚ), (0 : ℚ), (1 : ℚ))
        (by simp [α]) (by simp [α, _root_.Prod.ext_iff]) hij).elim
    · exact le_rfl
  have hnot_ind : ¬ IsIndependent α := by
    rw [isIndependent_iff]
    intro hind
    apply hind ⟨2, by decide⟩
    rintro ⟨x, y, z⟩ hmem
    simp only [Submodule.mem_iInf] at hmem
    have h0 := hmem ⟨0, by decide⟩ (by decide)
    have h1 := hmem ⟨1, by decide⟩ (by decide)
    rw [mem_orthogonalIdeal_iff] at h0 h1 ⊢
    have h0' : ((0 : ℚ) * x, 1 * y, 1 * z) = (0, 0, 0) := h0
    have h1' : ((1 : ℚ) * x, 0 * y, 1 * z) = (0, 0, 0) := h1
    simp only [zero_mul, one_mul, _root_.Prod.mk.injEq] at h0' h1'
    rcases h0' with ⟨_, hy, hz⟩
    rcases h1' with ⟨hx, _, _⟩
    subst hx hy hz
    simp [_root_.Prod.ext_iff]
  have hprec : ∃ β : List (ℚ × ℚ × ℚ), IsIndependent β ∧ OrthogonalPrec α β := by
    refine ⟨[((0 : ℚ), (0 : ℚ), (1 : ℚ))],
      isIndependent_singleton_iff.mpr (by simp [_root_.Prod.ext_iff]), ?_⟩
    refine OrthogonalPrec.head [(1, 0, 1), (1, 1, 0)] (lt_of_le_not_ge ?_ ?_)
    · rintro ⟨x, y, z⟩ hmem
      rw [mem_orthogonalIdeal_iff] at hmem ⊢
      have hmem' : ((0 : ℚ) * x, 1 * y, 1 * z) = (0, 0, 0) := hmem
      simp only [zero_mul, one_mul, _root_.Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨_, _, hz⟩
      subst hz
      simp
    · intro hle
      have hmem : ((0 : ℚ), (1 : ℚ), (0 : ℚ)) ∈ orthogonalIdeal ((0 : ℚ), (1 : ℚ), (1 : ℚ)) :=
        hle (mem_orthogonalIdeal_iff.mpr (by simp))
      rw [mem_orthogonalIdeal_iff] at hmem
      exact absurd hmem (by simp [_root_.Prod.ext_iff])
  have hcoh : TauCeti.IsCoherentRing (ℚ × ℚ × ℚ) :=
    Ring.isCoherentRing_stronglyDiscrete_wellFoundedGT_witnesses.2.2.2.1
  have hwf : WellFoundedGT { J : Ideal (ℚ × ℚ × ℚ) // J.FG } :=
    Ring.isCoherentRing_stronglyDiscrete_wellFoundedGT_witnesses.2.2.2.2.2
  exact ⟨hnz, hnd, hnot_ind, hprec,
    @exists_isIndependent_reflTransGen_orthogonalPrec _ _ hcoh _ hwf α hnz hnd⟩

end Witnesses

end Ideal

end Papers.arxiv_2401_15671
