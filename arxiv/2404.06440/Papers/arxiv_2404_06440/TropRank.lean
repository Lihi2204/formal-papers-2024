module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, "Degree of 1-dimensional
   tropical prevariety", arXiv:2404.06440, https://arxiv.org/abs/2404.06440. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.06440/README.md.
-/

public import Papers.arxiv_2404_06440.Basic

import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Congruence Classes, Potential Lemma, and Tropical Matrix Rank

Formalizes Remark 1.3 (congruence classes `E(V)` and open-cube injectivity), Lemma 1.4
(existence of separating potentials for strict minimum diagonal matrices), and Proposition 1.5
(characterization of tropical independence via tropical matrix rank) from Grigoriev
(`arXiv:2404.06440`).

## Main declarations

* `tropCongruentOn`, `tropCongruenceSetoid`, `congruent_minimal_rep_card_le`,
  `exists_open_cube_inj_congruence`: congruence classes on `V` and open-cube injectivity.
* `exists_potentials_of_strict_min_diag`: potential lemma for strict minimum diagonal matrices.
* `IsTropNonsingular`, `tropRank`, `tropMatrix`, `tropIndependentOn_iff_exists_tropRank_eq`,
  `max_indep_eq_sup_tropRank`: tropical matrix rank characterization of independence.

## Source correspondence

References to `min-plus_Hilbert-2.tex` (compiled text only):
* Remark 1.3 (lines 207–216): `congruent_minimal_rep_card_le`, `exists_open_cube_inj_congruence`.
* Lemma 1.4 (`\label{diagonal}`, lines 220–223): `exists_potentials_of_strict_min_diag`.
* Prop 1.5 (`\label{trank}`, lines 228–234): `tropIndependentOn_iff_exists_tropRank_eq`,
  `max_indep_eq_sup_tropRank`.

-/

@[expose] public section

namespace Papers.arxiv_2404_06440

/-! ### Congruence classes on `V` -/

/-- Two tropical polynomials are congruent on `V` when their tropical evaluations agree on `V`. -/
def tropCongruentOn {n : ℕ} (V : Set (Fin n → ℝ)) (f g : TropPoly n) : Prop :=
  ∀ x ∈ V, tropEval x f = tropEval x g

/-- The equivalence relation of congruence on `V` (`E(V)`). -/
def tropCongruenceSetoid {n : ℕ} (V : Set (Fin n → ℝ)) : Setoid (TropPoly n) where
  r := tropCongruentOn V
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h x hx ↦ (h x hx).symm, fun h₁ h₂ x hx ↦ (h₁ x hx).trans (h₂ x hx)⟩

private lemma tropEval_tropCertificate_le {n : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → TropPoly n) (b : ι → ℝ) (x : Fin n → ℝ) (j : ι) :
    tropEval x (tropCertificate f b) ≤ (b j : WithTop ℝ) + tropEval x (f j) := by
  rw [tropEval_tropCertificate]; exact Finset.inf_le (Finset.mem_univ j)

private lemma le_tropEval_tropCertificate {n : ℕ} {ι : Type*} [Fintype ι]
    {f : ι → TropPoly n} {b : ι → ℝ} {x : Fin n → ℝ} {a : WithTop ℝ}
    (h : ∀ j, a ≤ (b j : WithTop ℝ) + tropEval x (f j)) :
    a ≤ tropEval x (tropCertificate f b) := by
  rw [tropEval_tropCertificate]; exact Finset.le_inf fun j _ ↦ h j

private lemma exists_subset_tropMonomialsIndepOn_congruent {n : ℕ} (V : Set (Fin n → ℝ))
    (T : Finset (Fin n → ℕ)) (c : T → ℝ) :
    ∃ (S : Finset (Fin n → ℕ)) (b : S → ℝ), S ⊆ T ∧ TropMonomialsIndepOn V S ∧
      tropCongruentOn V (tropCertificate (fun s : T ↦ tropMonomial s.1) c)
        (tropCertificate (fun s : S ↦ tropMonomial s.1) b) := by
  classical
  let mset : Set ℕ := {m : ℕ | ∃ (S : Finset (Fin n → ℕ)) (b : S → ℝ), S ⊆ T ∧ S.card = m ∧
    tropCongruentOn V (tropCertificate (fun s : T ↦ tropMonomial s.1) c)
      (tropCertificate (fun s : S ↦ tropMonomial s.1) b)}
  obtain ⟨S, b, hST, hcard_inf, hcong⟩ :=
    Nat.sInf_mem (⟨T.card, T, c, fun _ h ↦ h, rfl, fun _ _ ↦ rfl⟩ : mset.Nonempty)
  refine ⟨S, b, hST, ?_, hcong⟩
  have hpt : ∀ s₀ : S, ∃ x ∈ V, tropEval x (tropMonomial s₀.1) ≠ ⊤ ∧ ∀ s : S, s ≠ s₀ →
      ((b s₀ : WithTop ℝ) + tropEval x (tropMonomial s₀.1)) <
        ((b s : WithTop ℝ) + tropEval x (tropMonomial s.1)) := fun s₀ ↦ by
    let S' := S.erase s₀.1
    let b' : S' → ℝ := fun s ↦ b ⟨s.1, Finset.erase_subset _ _ s.2⟩
    have hnot : ¬ tropCongruentOn V (tropCertificate (fun s : T ↦ tropMonomial s.1) c)
        (tropCertificate (fun s : S' ↦ tropMonomial s.1) b') := fun hc' ↦ by
      have hle : sInf mset ≤ S'.card :=
        Nat.sInf_le ⟨S', b', (Finset.erase_subset s₀.1 S).trans hST, rfl, hc'⟩
      have hlt : S'.card < S.card := Finset.card_erase_lt_of_mem s₀.2; omega
    simp only [tropCongruentOn, not_forall] at hnot; obtain ⟨x, hxV, hxne⟩ := hnot
    rw [hcong x hxV] at hxne
    have hsplit : tropEval x (tropCertificate (fun s : S ↦ tropMonomial s.1) b) =
        min ((b s₀ : WithTop ℝ) + tropEval x (tropMonomial s₀.1))
          (tropEval x (tropCertificate (fun s : S' ↦ tropMonomial s.1) b')) := by
      refine le_antisymm (le_min (tropEval_tropCertificate_le _ b x s₀)
          (le_tropEval_tropCertificate fun s ↦
            tropEval_tropCertificate_le _ b x ⟨s.1, Finset.erase_subset _ _ s.2⟩))
        (le_tropEval_tropCertificate fun s ↦ (eq_or_ne s s₀).elim (fun h ↦ by simp [h])
          fun hne ↦ (min_le_right _ _).trans (tropEval_tropCertificate_le _ b' x
            ⟨s.1, Finset.mem_erase.mpr ⟨fun heq ↦ hne (Subtype.ext heq), s.2⟩⟩))
    have hlt_min : ((b s₀ : WithTop ℝ) + tropEval x (tropMonomial s₀.1)) <
        tropEval x (tropCertificate (fun s : S' ↦ tropMonomial s.1) b') := by
      rw [hsplit] at hxne
      rcases lt_trichotomy ((b s₀ : WithTop ℝ) + tropEval x (tropMonomial s₀.1))
          (tropEval x (tropCertificate (fun s : S' ↦ tropMonomial s.1) b')) with h | h | h
      · exact h
      · exact False.elim (hxne ((min_eq_left h.le).trans h))
      · exact False.elim (hxne (min_eq_right h.le))
    exact ⟨x, hxV, tropEval_tropMonomial_ne_top _ _, fun s hne ↦ lt_of_lt_of_le hlt_min
      (tropEval_tropCertificate_le _ b' x
        ⟨s.1, Finset.mem_erase.mpr ⟨fun heq ↦ hne (Subtype.ext heq), s.2⟩⟩)⟩
  choose v hvV hvf hvstrict using hpt; exact ⟨b, v, hvV, hvf, hvstrict⟩

/-- Any tropical linear combination from `T ⊆ monomialDeclsLe n k` is congruent on `V` to a
tropical linear combination of an independent subset `S ⊆ T` of cardinality ≤ `tropHilbert V k`. -/
theorem congruent_minimal_rep_card_le {n k : ℕ} (V : Set (Fin n → ℝ))
    {T : Finset (Fin n → ℕ)} (hT : T ⊆ monomialDeclsLe n k) (c : T → ℝ)
    {f : TropPoly n} (hf : f = tropCertificate (fun s : T ↦ tropMonomial s.1) c) :
    ∃ (S : Finset (Fin n → ℕ)) (b : S → ℝ),
      S ⊆ monomialDeclsLe n k ∧ S ⊆ T ∧ TropMonomialsIndepOn V S ∧
      S.card ≤ tropHilbert V k ∧
      tropCongruentOn V f (tropCertificate (fun s : S ↦ tropMonomial s.1) b) := by
  obtain ⟨S, b, hST, hind, hcong⟩ := exists_subset_tropMonomialsIndepOn_congruent V T c
  exact ⟨S, b, hST.trans hT, hST, hind, card_le_tropHilbert (hST.trans hT) hind, hf ▸ hcong⟩

/-- There exists an independent subset `S ⊆ monomialDeclsLe n k` of cardinality `tropHilbert V k`
and an open cube in `ℝ^S` injecting into the congruence quotient `TropPoly n / E(V)`. -/
theorem exists_open_cube_inj_congruence {n : ℕ} (V : Set (Fin n → ℝ)) (k : ℕ) :
    ∃ (S : Finset (Fin n → ℕ)) (b : S → ℝ) (ε : ℝ),
      S ⊆ monomialDeclsLe n k ∧ S.card = tropHilbert V k ∧ 0 < ε ∧
      Set.InjOn (fun b' : S → ℝ ↦ Quotient.mk (tropCongruenceSetoid V)
          (tropCertificate (fun s : S ↦ tropMonomial s.1) b'))
        {b' : S → ℝ | ∀ s, |b' s - b s| < ε} := by
  classical
  obtain ⟨S, hS, hind, hcard⟩ := exists_finset_indep_card_eq_tropHilbert V k
  obtain ⟨b, v, hv, _, hcert⟩ := hind
  let offDiag : Finset (S × S) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let gap : S × S → ℝ := fun p ↦ (b p.2 + ∑ j : Fin n, (p.2.1 j : ℝ) * v p.1 j) -
      (b p.1 + ∑ j : Fin n, (p.1.1 j : ℝ) * v p.1 j)
  have hgap : ∀ p : S × S, p.1 ≠ p.2 → 0 < gap p := fun p hne ↦ by
    have hlt := hcert p.1 p.2 hne.symm
    simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt
    dsimp only [gap]; linarith
  obtain ⟨ε, hεpos, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : S × S, p.1 ≠ p.2 → 2 * ε ≤ gap p := by
    rcases offDiag.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, zero_lt_one, fun p hp ↦ False.elim (by
        have hm : p ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
        rw [hemp] at hm; exact Finset.notMem_empty p hm)⟩
    · let δ := offDiag.inf' hne gap
      have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun p hp ↦ hgap p (Finset.mem_filter.mp hp).2
      refine ⟨δ / 2, half_pos hδ, fun p hp ↦ ?_⟩
      have hp' : p ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
      have := Finset.inf'_le gap hp'; linarith
  refine ⟨S, b, ε, hS, hcard, hεpos, fun b₁ hb₁ b₂ hb₂ heq ↦ ?_⟩
  have hcert₁ : ∀ s₀ s : S, s ≠ s₀ →
      ((b₁ s₀ : WithTop ℝ) + tropEval (v s₀) (tropMonomial s₀.1)) <
        ((b₁ s : WithTop ℝ) + tropEval (v s₀) (tropMonomial s.1)) := fun s₀ s hne ↦ by
    simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe]
    have := abs_lt.mp (hb₁ s₀); have := abs_lt.mp (hb₁ s); have := hεle (s₀, s) hne.symm
    dsimp only [gap] at *; linarith
  have hcong : tropCongruentOn V (tropCertificate (fun s : S ↦ tropMonomial s.1) b₁)
      (tropCertificate (fun s : S ↦ tropMonomial s.1) b₂) := Quotient.exact heq
  have huniq := certificate_coeffs_unique hv (fun _ ↦ tropEval_tropMonomial_ne_top _ _) hcert₁
    (b' := fun s ↦ (b₂ s : WithTop ℝ)) fun x hx ↦ by
      rw [hcong x hx, tropEval_tropCertificate, MinTropical.Finset.untrop_sum']; rfl
  ext s; exact WithTop.coe_inj.mp (huniq s).symm

/-! ### Potential lemma for strict minimum diagonal matrices -/

private def walkCost {s : ℕ} (d : Fin s → Fin s → ℝ) : List (Fin s) → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => d x y + walkCost d (y :: rest)

private lemma walkCost_cons_append {s : ℕ} (d : Fin s → Fin s → ℝ) :
    ∀ (p : List (Fin s)) (x : Fin s) (q : List (Fin s)),
      walkCost d (p ++ x :: q) = walkCost d (p ++ [x]) + walkCost d (x :: q)
  | [], _, _ | [_], _, _ => by simp [walkCost]
  | a :: b :: p, x, q => by
    change d a b + walkCost d ((b :: p) ++ x :: q) =
      (d a b + walkCost d ((b :: p) ++ [x])) + walkCost d (x :: q)
    rw [walkCost_cons_append d (b :: p) x q]; ring

private lemma walkCost_append_singleton {s : ℕ} (d : Fin s → Fin s → ℝ) (z : Fin s) :
    ∀ p : List (Fin s), walkCost d (p ++ [z]) =
      ∑ r : Fin p.length, d (p[r]) (if h : r.1 + 1 < p.length then p[r.1 + 1] else z)
  | [] | [_] => by simp [walkCost]
  | a :: b :: tl => by
    change d a b + walkCost d ((b :: tl) ++ [z]) = _
    rw [walkCost_append_singleton d z (b :: tl), show (∑ r : Fin (a :: b :: tl).length,
      d ((a :: b :: tl)[r]) (if h : r.1 + 1 < (a :: b :: tl).length then
        (a :: b :: tl)[r.1 + 1] else z)) = _ from Fin.sum_univ_succ (n := (b :: tl).length) _]
    simp only [Fin.val_zero, zero_add, List.length_cons, List.getElem_cons_zero,
      List.getElem_cons_succ, Fin.val_succ, Nat.add_lt_add_iff_right]; rfl

private lemma exists_minimal_repeat {α : Type*} :
    ∀ l : List α, ¬ l.Nodup →
      ∃ (a b c : List α) (x : α), l = a ++ x :: b ++ x :: c ∧ (x :: b).Nodup
  | [], h => False.elim (h List.nodup_nil)
  | hd :: tl, h => by
    by_cases htl : tl.Nodup
    · have hmem : hd ∈ tl := by by_contra hn; exact h (List.nodup_cons.mpr ⟨hn, htl⟩)
      obtain ⟨b, c, rfl⟩ := List.append_of_mem hmem
      have hnb : hd ∉ b := fun hb ↦ (List.nodup_append.mp htl).2.2 hd hb hd List.mem_cons_self rfl
      exact ⟨[], b, c, hd, rfl, List.nodup_cons.mpr ⟨hnb, (List.nodup_append.mp htl).1⟩⟩
    · obtain ⟨a, b, c, x, rfl, hnd⟩ := exists_minimal_repeat tl htl
      exact ⟨hd :: a, b, c, x, rfl, hnd⟩

private lemma walkCost_cycle_ge_zero {s : ℕ} (W : Fin s → Fin s → ℝ) {δ ε : ℝ}
    (hδ : ∀ σ : Equiv.Perm (Fin s), σ ≠ 1 → δ ≤ ∑ i, (W i (σ i) - W i i))
    (hε_pos : 0 < ε) (hε_bound : (s : ℝ) * ε ≤ δ) (d : Fin s → Fin s → ℝ)
    (hd : ∀ x y, d x y = if x = y then 0 else W y x - W x x - ε) (x : Fin s) (b : List (Fin s))
    (hnd : (x :: b).Nodup) : 0 ≤ walkCost d (x :: b ++ [x]) := by
  cases b with
  | nil => simp [walkCost, hd]
  | cons y b' =>
    let c := x :: y :: b'
    have hc_le : c.length ≤ s := (List.Nodup.length_le_card hnd).trans_eq (Fintype.card_fin s)
    have hc_ne : NeZero c.length := ⟨by simp [c]⟩
    let ι : Fin c.length ↪ Fin s :=
      ⟨fun r ↦ c[r], fun _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)⟩
    let rot : Equiv.Perm (Fin c.length) := Equiv.addRight (1 : Fin c.length)
    let σ : Equiv.Perm (Fin s) := (rot⁻¹ : Equiv.Perm _).viaEmbedding ι
    have h1_lt : 1 < c.length := by simp [c]
    have hval1 : (1 : Fin c.length).1 = 1 := by rw [Fin.val_one' c.length, Nat.mod_eq_of_lt h1_lt]
    have hσ_ne : σ ≠ 1 := by
      intro h1; have h0 := DFunLike.congr_fun h1 (ι (rot 0))
      rw [show σ (ι (rot 0)) = ι 0 by simp [σ, Equiv.Perm.viaEmbedding_apply, rot.symm_apply_apply],
        Equiv.Perm.one_apply] at h0
      have hrot := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h0)
      simp only [rot, Equiv.coe_addRight, Fin.ext_iff, Fin.val_zero, hval1, zero_add] at hrot; omega
    have hnext : ∀ r : Fin c.length,
        (if h : r.1 + 1 < c.length then c[r.1 + 1] else x) = ι (rot r) := fun r ↦ by
      split_ifs with hl
      · simp [ι, show (rot r : Fin c.length).1 = r.1 + 1 by
          simp [rot, Fin.val_add, Nat.mod_eq_of_lt hl]]
      · have hle : r.1 + 1 = c.length := by have := r.2; omega
        simp [ι, show (rot r : Fin c.length) = 0 from Fin.ext (by simp [rot, Fin.val_add, hle]), c]
    have hne_pair : ∀ r : Fin c.length, ι r ≠ ι (rot r) := fun r heq ↦ by
      have hm : (r.1 + 1) % c.length = r.1 := by
        simpa [rot, Fin.val_add, hval1] using (congrArg Fin.val (ι.injective heq)).symm
      rcases Nat.lt_or_ge (r.1 + 1) c.length with hlt | _
      · rw [Nat.mod_eq_of_lt hlt] at hm; omega
      · have := r.2; have hle : r.1 + 1 = c.length := by omega
        rw [hle, Nat.mod_self] at hm; omega
    have hcost_sum : walkCost d (c ++ [x]) = ∑ r : Fin c.length, d (ι r) (ι (rot r)) := by
      rw [walkCost_append_singleton d x c]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hnext r]; rfl
    have hperm_sum : ∑ r : Fin c.length, (W (ι (rot r)) (ι r) - W (ι r) (ι r)) =
        ∑ i : Fin s, (W i (σ i) - W i i) := by
      rw [Finset.sum_sub_distrib,
        (Equiv.sum_comp rot (fun r ↦ W (ι r) (ι r))).symm, ← Finset.sum_sub_distrib]
      let S : Finset (Fin s) := Finset.univ.image ι
      have hout : ∑ i ∈ Finset.univ \ S, (W i (σ i) - W i i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hn : i ∉ Set.range ι := fun ⟨r, hr⟩ ↦
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
          simp only [σ]; rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ ι i hn, sub_self]
      rw [(Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _), hout, add_zero,
        Finset.sum_image (fun _ _ _ _ h ↦ ι.injective h),
        ← Equiv.sum_comp rot (fun r ↦ W (ι r) (σ (ι r)) - W (ι r) (ι r))]
      exact Finset.sum_congr rfl fun r _ ↦ by
        simp [σ, Equiv.Perm.viaEmbedding_apply, rot.symm_apply_apply]
    have hsum_d : ∑ r : Fin c.length, d (ι r) (ι (rot r)) =
        (∑ r : Fin c.length, (W (ι (rot r)) (ι r) - W (ι r) (ι r))) - (c.length : ℝ) * ε := by
      have hterm : ∀ r : Fin c.length,
          d (ι r) (ι (rot r)) = (W (ι (rot r)) (ι r) - W (ι r) (ι r)) - ε := fun r ↦ by
        rw [hd]; split_ifs with heq
        · exact False.elim (hne_pair r heq)
        · rfl
      simp [hterm, Finset.sum_sub_distrib]
    rw [hcost_sum, hsum_d, hperm_sum]; have hσ_bound := hδ σ hσ_ne
    have hclen_le : (c.length : ℝ) * ε ≤ (s : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc_le) hε_pos.le
    linarith

private lemma walk_reduce_nodup {s : ℕ} (d : Fin s → Fin s → ℝ)
    (hcyc : ∀ (x : Fin s) (b : List (Fin s)), (x :: b).Nodup → 0 ≤ walkCost d (x :: b ++ [x])) :
    ∀ (l : List (Fin s)), ∃ l' : List (Fin s),
      l'.Nodup ∧ l'.head? = l.head? ∧ walkCost d l' ≤ walkCost d l
  | l => by
    by_cases hnd : l.Nodup; · exact ⟨l, hnd, rfl, le_rfl⟩
    · obtain ⟨a, b, c, x, rfl, hxb⟩ := exists_minimal_repeat l hnd
      have hlen : (a ++ x :: c).length < (a ++ x :: b ++ x :: c).length := by
        simp only [List.length_append, List.length_cons]; omega
      obtain ⟨l', hl'nd, hl'hd, hl'cost⟩ := walk_reduce_nodup d hcyc (a ++ x :: c)
      refine ⟨l', hl'nd, by rw [hl'hd]; cases a <;> simp, ?_⟩
      have hs1 := walkCost_cons_append d a x (b ++ x :: c)
      have hs2 := walkCost_cons_append d (x :: b) x c
      have hs3 := walkCost_cons_append d a x c
      rw [show a ++ x :: b ++ x :: c = a ++ x :: (b ++ x :: c) by simp [List.append_assoc],
        hs1, show x :: (b ++ x :: c) = (x :: b) ++ x :: c from rfl, hs2]
      linarith [hcyc x b hxb, hs3]
termination_by l => l.length

private noncomputable def bellmanDp {s : ℕ} [NeZero s] (d : Fin s → Fin s → ℝ) : ℕ → Fin s → ℝ
  | 0, _ => 0
  | k + 1, i => Finset.univ.inf' Finset.univ_nonempty fun l ↦ d i l + bellmanDp d k l

private lemma bellmanDp_antitone {s : ℕ} [NeZero s] (d : Fin s → Fin s → ℝ)
    (hdiag : ∀ i, d i i = 0) (k : ℕ) (i : Fin s) : bellmanDp d (k + 1) i ≤ bellmanDp d k i :=
  (Finset.inf'_le (fun l ↦ d i l + bellmanDp d k l) (Finset.mem_univ i)).trans_eq
    (by rw [hdiag i, zero_add])

private lemma bellmanDp_le_of_le {s : ℕ} [NeZero s] (d : Fin s → Fin s → ℝ)
    (hdiag : ∀ i, d i i = 0) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin s) :
    bellmanDp d k₂ i ≤ bellmanDp d k₁ i := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact (bellmanDp_antitone d hdiag _ i).trans ih

private lemma bellmanDp_le_walkCost {s : ℕ} [NeZero s] (d : Fin s → Fin s → ℝ) :
    ∀ (k : ℕ) (i : Fin s) (tl : List (Fin s)),
      tl.length = k → bellmanDp d k i ≤ walkCost d (i :: tl)
  | 0, _, _, h => by obtain rfl := List.length_eq_zero_iff.mp h; simp [bellmanDp, walkCost]
  | _ + 1, _, [], h => by simp at h
  | k + 1, i, j :: tl', h => calc
      bellmanDp d (k + 1) i ≤ d i j + bellmanDp d k j :=
        Finset.inf'_le (fun l ↦ d i l + bellmanDp d k l) (Finset.mem_univ j)
      _ ≤ d i j + walkCost d (j :: tl') :=
        add_le_add le_rfl (bellmanDp_le_walkCost d k j tl' (by simpa using h))
      _ = walkCost d (i :: j :: tl') := rfl

private lemma exists_walk_eq_bellmanDp {s : ℕ} [NeZero s] (d : Fin s → Fin s → ℝ) :
    ∀ (k : ℕ) (i : Fin s), ∃ tl : List (Fin s),
      tl.length = k ∧ walkCost d (i :: tl) = bellmanDp d k i
  | 0, _ => ⟨[], rfl, rfl⟩
  | k + 1, i => by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun l ↦ d i l + bellmanDp d k l)
    obtain ⟨tl', hlen, hcost⟩ := exists_walk_eq_bellmanDp d k j
    exact ⟨j :: tl', by simp [hlen], by rw [walkCost, hcost, ← hj]; rfl⟩

/-- If the diagonal sum of an `s × s` real matrix `W` is strictly smaller than the sum along
every non-identity permutation, then there exist potentials `w : Fin s → ℝ` such that
`W i i + w i < W l i + w l` for all `i ≠ l`. -/
theorem exists_potentials_of_strict_min_diag {s : ℕ} (W : Fin s → Fin s → ℝ)
    (hW : ∀ σ : Equiv.Perm (Fin s), σ ≠ 1 → ∑ i, W i i < ∑ i, W i (σ i)) :
    ∃ w : Fin s → ℝ, ∀ i l, i ≠ l → W i i + w i < W l i + w l := by
  classical
  by_cases hs : s ≤ 1
  · exact ⟨fun _ ↦ 0, fun i l hne ↦ False.elim (hne (Fin.ext (by omega)))⟩
  · have : NeZero s := ⟨by omega⟩
    let perms : Finset (Equiv.Perm (Fin s)) := Finset.univ.filter fun σ ↦ σ ≠ 1
    have hperms : perms.Nonempty := by
      let i₀ : Fin s := ⟨0, by omega⟩; let i₁ : Fin s := ⟨1, by omega⟩
      refine ⟨Equiv.swap i₀ i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩⟩
      have h0 := DFunLike.congr_fun h i₀
      simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply, Fin.ext_iff, i₀, i₁] at h0; omega
    let δ := perms.inf' hperms fun σ ↦ ∑ i, (W i (σ i) - W i i)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hperms).mpr fun σ hσ ↦ by
      have := hW σ (Finset.mem_filter.mp hσ).2; rw [Finset.sum_sub_distrib]; linarith
    have hδ_le : ∀ σ : Equiv.Perm (Fin s), σ ≠ 1 → δ ≤ ∑ i, (W i (σ i) - W i i) :=
      fun σ hσ ↦ Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩)
    let ε : ℝ := δ / ((s : ℝ) + 1)
    have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
    have hε_bound : (s : ℝ) * ε ≤ δ := by
      rw [show (s : ℝ) * (δ / ((s : ℝ) + 1)) = ((s : ℝ) / ((s : ℝ) + 1)) * δ by ring]
      exact mul_le_of_le_one_left hδ_pos.le ((div_le_one (by positivity)).mpr (by linarith))
    let d : Fin s → Fin s → ℝ := fun x y ↦ if x = y then 0 else W y x - W x x - ε
    have hcyc := walkCost_cycle_ge_zero W hδ_le hε_pos hε_bound d (fun _ _ ↦ rfl)
    have hdiag : ∀ i, d i i = 0 := fun i ↦ by dsimp only [d]; simp
    have hdp_eq : ∀ i : Fin s, bellmanDp d (s + 1) i = bellmanDp d s i := fun i ↦ by
      refine le_antisymm (bellmanDp_antitone d hdiag s i) ?_
      obtain ⟨tl, _, hcost⟩ := exists_walk_eq_bellmanDp d (s + 1) i
      obtain ⟨l', hl'nd, hl'hd, hl'cost⟩ := walk_reduce_nodup d hcyc (i :: tl)
      cases l' with
      | nil => simp at hl'hd
      | cons j tl' =>
        obtain rfl : j = i := Option.some.inj (by simpa using hl'hd)
        have hlen : tl'.length ≤ s := by
          have := List.Nodup.length_le_card hl'nd; simp at this; omega
        calc bellmanDp d s j ≤ bellmanDp d tl'.length j := bellmanDp_le_of_le d hdiag hlen j
          _ ≤ walkCost d (j :: tl') := bellmanDp_le_walkCost d tl'.length j tl' rfl
          _ ≤ walkCost d (j :: tl) := hl'cost
          _ = bellmanDp d (s + 1) j := hcost
    refine ⟨bellmanDp d s, fun i l hne ↦ ?_⟩
    have h1 : bellmanDp d s i ≤ d i l + bellmanDp d s l := by
      rw [← hdp_eq i]; exact Finset.inf'_le (fun r ↦ d i r + bellmanDp d s r) (Finset.mem_univ l)
    rw [show d i l = W l i - W i i - ε by dsimp only [d]; simp [hne]] at h1; linarith

/-! ### Tropical rank and Proposition 1.5 -/

/-- A square matrix `M` over `WithTop ℝ` is tropically nonsingular when some permutation `σ` has
finite matching sum strictly smaller than all other permutations. -/
def IsTropNonsingular {r : ℕ} (M : Fin r → Fin r → WithTop ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), (∀ i, M i (σ i) ≠ ⊤) ∧
    ∀ τ : Equiv.Perm (Fin r), τ ≠ σ → ∑ i, M i (σ i) < ∑ i, M i (τ i)

/-- The tropical rank of `A : Fin m → Fin s → WithTop ℝ`: largest size of a tropically
nonsingular square submatrix. -/
noncomputable def tropRank {m s : ℕ} (A : Fin m → Fin s → WithTop ℝ) : ℕ :=
  sSup {r : ℕ | ∃ (row : Fin r ↪ Fin m) (col : Fin r ↪ Fin s),
    IsTropNonsingular (fun i j ↦ A (row i) (col j))}

/-- The evaluation matrix `(i, j) ↦ tropEval (v j) (f i)` of polynomials `f` at points `v`. -/
noncomputable def tropMatrix {n m s : ℕ} (f : Fin m → TropPoly n) (v : Fin s → Fin n → ℝ) :
    Fin m → Fin s → WithTop ℝ := fun i j ↦ tropEval (v j) (f i)

private lemma tropRank_set_ne {m s : ℕ} (A : Fin m → Fin s → WithTop ℝ) :
    {r : ℕ | ∃ (row : Fin r ↪ Fin m) (col : Fin r ↪ Fin s),
      IsTropNonsingular (fun i j ↦ A (row i) (col j))}.Nonempty :=
  ⟨0, Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty,
    1, isEmptyElim, fun τ hτ ↦ False.elim (hτ (Subsingleton.elim τ 1))⟩

private lemma tropRank_set_bdd {m s : ℕ} (A : Fin m → Fin s → WithTop ℝ) :
    BddAbove {r : ℕ | ∃ (row : Fin r ↪ Fin m) (col : Fin r ↪ Fin s),
      IsTropNonsingular (fun i j ↦ A (row i) (col j))} :=
  ⟨m, by rintro r ⟨row, _, _⟩; simpa using Fintype.card_le_of_injective row row.injective⟩

private lemma tropRank_le_left {m s : ℕ} (A : Fin m → Fin s → WithTop ℝ) : tropRank A ≤ m :=
  csSup_le (tropRank_set_ne A) fun _ ⟨row, _, _⟩ ↦ by
    simpa using Fintype.card_le_of_injective row row.injective

private lemma withTop_sum_lt_sum_of_ne_top {ι : Type*} [Fintype ι]
    {u w : ι → WithTop ℝ} (hu : ∀ i, u i ≠ ⊤) (hle : ∀ i, u i ≤ w i)
    {i₀ : ι} (hlt : u i₀ < w i₀) : ∑ i : ι, u i < ∑ i : ι, w i := by
  by_cases hw : ∀ i, w i ≠ ⊤
  · let u' : ι → ℝ := fun i ↦ WithTop.untop (u i) (hu i)
    let w' : ι → ℝ := fun i ↦ WithTop.untop (w i) (hw i)
    have huc : ∀ i, (u' i : WithTop ℝ) = u i := fun i ↦ WithTop.coe_untop _ _
    have hwc : ∀ i, (w' i : WithTop ℝ) = w i := fun i ↦ WithTop.coe_untop _ _
    rw [show ∑ i, u i = ((∑ i, u' i : ℝ) : WithTop ℝ) by simp_rw [← huc, WithTop.coe_sum],
      show ∑ i, w i = ((∑ i, w' i : ℝ) : WithTop ℝ) by simp_rw [← hwc, WithTop.coe_sum],
      WithTop.coe_lt_coe]
    exact Finset.sum_lt_sum
      (fun i _ ↦ WithTop.coe_le_coe.mp ((huc i).symm ▸ (hwc i).symm ▸ hle i))
      ⟨i₀, Finset.mem_univ i₀, WithTop.coe_lt_coe.mp ((huc i₀).symm ▸ (hwc i₀).symm ▸ hlt)⟩
  · push Not at hw; obtain ⟨i₁, hi₁⟩ := hw
    rw [WithTop.sum_eq_top.mpr ⟨i₁, Finset.mem_univ i₁, hi₁⟩]
    exact WithTop.lt_top_iff_ne_top.mpr (WithTop.sum_ne_top.mpr fun i _ ↦ hu i)

private lemma withTop_add_lt_add_left_iff {a b c : WithTop ℝ} (ha : a ≠ ⊤) :
    a + b < a + c ↔ b < c := by
  cases a with
  | top => exact False.elim (ha rfl)
  | coe _ => cases b <;> cases c <;> simp [← WithTop.coe_add]

/-- A finite family of tropical polynomials `f : Fin m → TropPoly n` is tropically independent on
`V` iff there exist `m` points in `V` whose evaluation matrix has tropical rank `m`. -/
theorem tropIndependentOn_iff_exists_tropRank_eq {n m : ℕ} (V : Set (Fin n → ℝ))
    (f : Fin m → TropPoly n) :
    TropIndependentOn V f ↔
      ∃ v : Fin m → Fin n → ℝ, (∀ j, v j ∈ V) ∧ tropRank (tropMatrix f v) = m := by
  constructor
  · rintro ⟨b, v, hv, hf, hcert⟩
    refine ⟨v, hv, le_antisymm (tropRank_le_left _) (le_csSup (tropRank_set_bdd _)
      ⟨Function.Embedding.refl _, Function.Embedding.refl _, 1, hf, fun τ hτ ↦ ?_⟩)⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, τ i₀ ≠ i₀ := by
      by_contra hall; push Not at hall; exact hτ (Equiv.ext hall)
    let u : Fin m → WithTop ℝ := fun i ↦ (b (τ i) : WithTop ℝ) + tropEval (v (τ i)) (f (τ i))
    let w : Fin m → WithTop ℝ := fun i ↦ (b i : WithTop ℝ) + tropEval (v (τ i)) (f i)
    have hlt := withTop_sum_lt_sum_of_ne_top (u := u) (w := w)
      (fun i ↦ WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, hf (τ i)⟩)
      (fun i ↦ (eq_or_ne (τ i) i).elim (fun h ↦ by simp [u, w, h])
        fun h ↦ (hcert (τ i) i h.symm).le)
      (hcert (τ i₀) i₀ hi₀.symm)
    rw [show ∑ i : Fin m, u i =
        (∑ i : Fin m, (b i : WithTop ℝ)) + ∑ i : Fin m, tropEval (v i) (f i) by
      simp only [u, Finset.sum_add_distrib]
      congr 1; · exact Equiv.sum_comp τ (fun i ↦ (b i : WithTop ℝ))
      · exact Equiv.sum_comp τ (fun i ↦ tropEval (v i) (f i)),
      show ∑ i : Fin m, w i =
        (∑ i : Fin m, (b i : WithTop ℝ)) + ∑ i : Fin m, tropEval (v (τ i)) (f i) by
      simp only [w, Finset.sum_add_distrib]] at hlt
    exact (withTop_add_lt_add_left_iff
      (WithTop.sum_ne_top.mpr fun _ _ ↦ WithTop.coe_ne_top)).mp hlt
  · rintro ⟨v, hv, hrank⟩
    have hmem := Nat.sSup_mem (tropRank_set_ne (tropMatrix f v)) (tropRank_set_bdd (tropMatrix f v))
    change tropRank (tropMatrix f v) ∈ _ at hmem; rw [hrank] at hmem
    obtain ⟨row, col, σ, hσ_ne, hσ_min⟩ := hmem
    let eRow : Fin m ≃ Fin m := Equiv.ofBijective row
      ((Fintype.bijective_iff_injective_and_card row).mpr ⟨row.injective, rfl⟩)
    let M : Fin m → Fin m → WithTop ℝ := fun i j ↦ tropMatrix f v (row i) (col j)
    have hf_ne : ∀ k : Fin m, f k ≠ 0 := fun k ↦ by
      obtain ⟨i, rfl⟩ := eRow.surjective k
      exact (tropEval_eq_top_iff (v (col (σ i))) (f (eRow i))).not.mp (hσ_ne i)
    have hM_ne : ∀ i j : Fin m, M i j ≠ ⊤ :=
      fun i j ↦ tropEval_ne_top_of_ne_zero (v (col j)) (hf_ne (row i))
    let W : Fin m → Fin m → ℝ := fun i l ↦ WithTop.untop (M i (σ l)) (hM_ne i (σ l))
    have hW : ∀ τ : Equiv.Perm (Fin m), τ ≠ 1 → ∑ i, W i i < ∑ i, W i (τ i) := fun τ hτ ↦ by
      have hlt := hσ_min (σ * τ) (fun heq ↦ hτ (mul_left_cancel (a := σ) (by simpa using heq)))
      rw [← WithTop.coe_lt_coe,
        show ((∑ i, W i i : ℝ) : WithTop ℝ) = ∑ i, M i (σ i) by
          rw [WithTop.coe_sum]; exact Finset.sum_congr rfl fun i _ ↦ WithTop.coe_untop _ _,
        show ((∑ i, W i (τ i) : ℝ) : WithTop ℝ) = ∑ i, M i ((σ * τ) i) by
          rw [WithTop.coe_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Equiv.Perm.mul_apply]; exact WithTop.coe_untop _ _]
      exact hlt
    obtain ⟨w, hw⟩ := exists_potentials_of_strict_min_diag W hW
    let v' : Fin m → Fin n → ℝ := fun k ↦ v (col (σ (eRow.symm k)))
    refine ⟨fun k ↦ w (eRow.symm k), v', fun k ↦ hv _,
      fun k ↦ tropEval_ne_top_of_ne_zero _ (hf_ne k), fun k₀ k hne ↦ ?_⟩
    have hlt := hw (eRow.symm k₀) (eRow.symm k) fun h ↦ hne (eRow.symm.injective h).symm
    have hWeq : ∀ a b : Fin m, (W (eRow.symm a) (eRow.symm b) : WithTop ℝ) =
        tropEval (v' b) (f a) := fun a b ↦ by
      rw [WithTop.coe_untop]; change tropEval (v (col (σ (eRow.symm b))))
        (f (eRow (eRow.symm a))) = _; rw [eRow.apply_symm_apply]
    rw [← WithTop.coe_lt_coe, WithTop.coe_add, WithTop.coe_add, hWeq, hWeq] at hlt
    simpa [add_comm] using hlt

/-- The maximum number of tropically independent polynomials among `f : Fin m → TropPoly n` on
`V` equals the supremum of `tropRank (tropMatrix f v)` over finite point families `v` in `V`. -/
theorem max_indep_eq_sup_tropRank {n m : ℕ} (V : Set (Fin n → ℝ)) (f : Fin m → TropPoly n) :
    sSup {r : ℕ | ∃ row : Fin r ↪ Fin m, TropIndependentOn V (f ∘ row)} =
      sSup {r : ℕ | ∃ (s : ℕ) (v : Fin s → Fin n → ℝ),
        (∀ j, v j ∈ V) ∧ tropRank (tropMatrix f v) = r} := by
  let S₁ : Set ℕ := {r | ∃ row : Fin r ↪ Fin m, TropIndependentOn V (f ∘ row)}
  let S₂ : Set ℕ := {r | ∃ (s : ℕ) (v : Fin s → Fin n → ℝ),
    (∀ j, v j ∈ V) ∧ tropRank (tropMatrix f v) = r}
  have hlne : S₁.Nonempty := ⟨0, Function.Embedding.ofIsEmpty,
    isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have hlb : BddAbove S₁ := ⟨m, by
    rintro r ⟨row, _⟩; simpa using Fintype.card_le_of_injective row row.injective⟩
  have hrne : S₂.Nonempty := ⟨0, 0, Fin.elim0, fun j ↦ Fin.elim0 j,
    Nat.eq_zero_of_le_zero (csSup_le (tropRank_set_ne _) fun _ ⟨_, col, _⟩ ↦ by
      simpa using Fintype.card_le_of_injective col col.injective)⟩
  have hrb : BddAbove S₂ := ⟨m, by rintro r ⟨s, v, _, rfl⟩; exact tropRank_le_left _⟩
  apply le_antisymm
  · refine csSup_le hlne fun r ⟨row, hind⟩ ↦ ?_
    obtain ⟨v, hv, hrank⟩ := (tropIndependentOn_iff_exists_tropRank_eq V (f ∘ row)).mp hind
    have hm := Nat.sSup_mem (tropRank_set_ne (tropMatrix (f ∘ row) v))
      (tropRank_set_bdd (tropMatrix (f ∘ row) v))
    change tropRank (tropMatrix (f ∘ row) v) ∈ _ at hm; rw [hrank] at hm
    obtain ⟨row', col', hns⟩ := hm
    exact (le_csSup (tropRank_set_bdd _) ⟨row'.trans row, col', hns⟩).trans
      (le_csSup hrb ⟨r, v, hv, rfl⟩)
  · refine csSup_le hrne fun r ⟨s, v, hv, hrank⟩ ↦ ?_
    have hm := Nat.sSup_mem (tropRank_set_ne (tropMatrix f v)) (tropRank_set_bdd (tropMatrix f v))
    change tropRank (tropMatrix f v) ∈ _ at hm; rw [hrank] at hm
    obtain ⟨row, col, hns⟩ := hm
    have hk : tropRank (tropMatrix (f ∘ row) (fun j ↦ v (col j))) = r := le_antisymm
      (tropRank_le_left _)
      (le_csSup (tropRank_set_bdd _) ⟨Function.Embedding.refl _, Function.Embedding.refl _, hns⟩)
    exact le_csSup hlb ⟨row,
      (tropIndependentOn_iff_exists_tropRank_eq V (f ∘ row)).mpr ⟨_, fun j ↦ hv (col j), hk⟩⟩

end Papers.arxiv_2404_06440
