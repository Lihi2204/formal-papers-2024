module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew V. Sills, "A refinement of the
   multinomial distribution with application", arXiv:2409.05788,
   https://arxiv.org/abs/2409.05788, DOI: https://doi.org/10.1007/978-3-031-69706-7_9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05788.QMultinomial
public import TauCeti.Data.Finset.Inversions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Multiset Permutation Inversions and MacMahon's Generating Function

This module formalizes the combinatorial theory of multiset permutation inversions in Andrew V.
Sills, *A Refinement of the Multinomial Distribution with Application* (`arXiv:2409.05788`),
covering Section 1 (the inversion counting function $\mathrm{inv}(y_1, \dots, y_k; i)$, MacMahon's
$q$-multinomial generating function, and its $q = 1$ specialization) and Section 2.2–2.3 (the
$(1, 1, 1)$ inversion distribution and the inversion-count form of Farsi's noncommutative
$q$-multinomial expansion).

## Main declarations

* `Papers.arxiv_2409_05788.multisetPerms`: the finset of permutations of the multiset
  $\{1^{y_1} 2^{y_2} \cdots k^{y_k}\}$ represented as words `Fin (∑ r, y r) → Fin k`.
* `Papers.arxiv_2409_05788.card_inversions_le_maxInversions`: every permutation of
  $\{1^{y_1} \cdots k^{y_k}\}$ has at most $\sum_{i < j} y_i y_j$ inversions.
* `Papers.arxiv_2409_05788.invCount`: the count $\mathrm{inv}(y_1, \dots, y_k; i)$ of multiset
  permutations with exactly $i$ inversions.
* `Papers.arxiv_2409_05788.sum_invCount_mul_pow`: MacMahon's inversion generating function
  $\sum_{i=0}^{M} \mathrm{inv}(y_1, \dots, y_k; i)\, q^i =
  \binom{y_1 + \cdots + y_k}{y_1, \dots, y_k}_q$.
* `Papers.arxiv_2409_05788.sum_invCount_mul_X_pow`: polynomial version of MacMahon's generating
  function in $R[X]$.
* `Papers.arxiv_2409_05788.invCount_zero` and
  `Papers.arxiv_2409_05788.invCount_maxInversions`: uniqueness of the minimum-inversion ($0$)
  and maximum-inversion ($\sum_{i < j} y_i y_j$) multiset permutations.
* `Papers.arxiv_2409_05788.sum_invCount` and `Papers.arxiv_2409_05788.card_multisetPerms`:
  total count $\sum_i \mathrm{inv}(y_1, \dots, y_k; i) = \#\mathrm{multisetPerms}(y) =
  \binom{y_1 + \cdots + y_k}{y_1, \dots, y_k}$.
* `Papers.arxiv_2409_05788.farsi_macMahon_expansion`: noncommutative $q$-multinomial expansion
  with inversion-generating coefficients.
* `Papers.arxiv_2409_05788.invCount_one_one_one`: explicit inversion counts $(1, 2, 2, 1)$ for
  permutations of $\{1, 2, 3\}$.

## Source correspondence

* Section 1, Eq. `\eqref{invgf}` (lines 140–155): `multisetPerms`, `invCount`,
  `card_inversions_le_maxInversions`, `invCount_eq_zero_of_maxInversions_lt`,
  `sum_invCount_mul_pow`, `sum_invCount_mul_X_pow`, `invCount_zero`, `invCount_maxInversions`.
* Section 1, Eq. `\eqref{numinv}` (lines 157–161): `sum_invCount`, `card_multisetPerms`.
* Section 2.2, Table 2 (lines 286–311): `invCount_one_one_one`.
* Section 2.3, Eq. `\eqref{convert}` (lines 359–367): `farsi_macMahon_expansion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_05788

open scoped Finset Polynomial

section MultisetPerms

/-- The finset of permutations of the multiset $\{1^{y_1} 2^{y_2} \cdots k^{y_k}\}$, represented as
words `w : Fin (∑ r, y r) → Fin k` in which each symbol `r : Fin k` appears `y r` times. -/
def multisetPerms {k : ℕ} (y : Fin k → ℕ) : Finset (Fin (∑ r, y r) → Fin k) :=
  Finset.univ.filter fun w ↦ ∀ r : Fin k, #{a : Fin (∑ r, y r) | w a = r} = y r

/-- Membership characterization for `multisetPerms y`. -/
@[simp, grind =]
theorem mem_multisetPerms_iff {k : ℕ} {y : Fin k → ℕ} {w : Fin (∑ r, y r) → Fin k} :
    w ∈ multisetPerms y ↔ ∀ r : Fin k, #{a : Fin (∑ r, y r) | w a = r} = y r := by
  simp [multisetPerms]

/-- On the empty alphabet `Fin 0`, `multisetPerms y` consists solely of `Fin.elim0`. -/
@[simp]
theorem multisetPerms_zero_len (y : Fin 0 → ℕ) : multisetPerms y = {Fin.elim0} := by
  ext w
  exact ⟨fun _ ↦ Finset.mem_singleton.mpr (funext fun i ↦ Fin.elim0 (w i)),
    fun _ ↦ mem_multisetPerms_iff.mpr fun r ↦ Fin.elim0 r⟩

/-- For the zero multiplicity vector on `Fin k`, `multisetPerms 0` is the singleton containing the
unique empty word. -/
theorem multisetPerms_zero (k : ℕ) :
    multisetPerms (0 : Fin k → ℕ) = {fun i ↦ Fin.elim0 (Fin.cast (by simp) i)} := by
  ext w
  simp only [mem_multisetPerms_iff, Pi.zero_apply, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left, Finset.mem_singleton]
  refine ⟨fun _ ↦ funext fun i ↦ ?_, fun _ r a ↦ ?_⟩
  · have hi := i.isLt
    simp at hi
  · have ha := a.isLt
    simp at ha

/-- There is a unique permutation of the empty multiset `{}`. -/
@[simp]
theorem card_multisetPerms_zero (k : ℕ) : #(multisetPerms (0 : Fin k → ℕ)) = 1 := by
  rw [multisetPerms_zero, Finset.card_singleton]

/-- Every permutation `w` of the multiset $\{1^{y_1} \cdots k^{y_k}\}$ has at most
$\sum_{1 \le i < j \le k} y_i y_j$ inversions. -/
theorem card_inversions_le_maxInversions {k : ℕ} {y : Fin k → ℕ}
    {w : Fin (∑ r, y r) → Fin k} (hw : w ∈ multisetPerms y) :
    #(Finset.univ.inversions w) ≤ maxInversions y := by
  have hw' : ∀ r : Fin k, #{a : Fin (∑ r, y r) | w a = r} = y r := mem_multisetPerms_iff.mp hw
  let f : Fin (∑ r, y r) × Fin (∑ r, y r) → Fin k × Fin k := fun p ↦ (w p.2, w p.1)
  have hmaps : ∀ p ∈ Finset.univ.inversions w, f p ∈ orderedPairs k := by
    intro p hp
    rw [Finset.mem_inversions] at hp
    exact mem_orderedPairs.mpr hp.2.2.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps, maxInversions_def]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hsub : {p ∈ Finset.univ.inversions w | f p = q} ⊆
      (Finset.univ.filter fun a : Fin (∑ r, y r) ↦ w a = q.2) ×ˢ
        (Finset.univ.filter fun b : Fin (∑ r, y r) ↦ w b = q.1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, f] at hp ⊢
    exact ⟨congrArg Prod.snd hp.2, congrArg Prod.fst hp.2⟩
  calc
    #{p ∈ Finset.univ.inversions w | f p = q}
      ≤ #((Finset.univ.filter fun a : Fin (∑ r, y r) ↦ w a = q.2) ×ˢ
            (Finset.univ.filter fun b : Fin (∑ r, y r) ↦ w b = q.1)) :=
        Finset.card_le_card hsub
    _ = #{a : Fin (∑ r, y r) | w a = q.2} * #{b : Fin (∑ r, y r) | w b = q.1} :=
        Finset.card_product _ _
    _ = y q.2 * y q.1 := by rw [hw' q.2, hw' q.1]
    _ = y q.1 * y q.2 := Nat.mul_comm _ _

end MultisetPerms

section MacMahon

/-- The number $\mathrm{inv}(y_1, \dots, y_k; i)$ of permutations of the multiset
$\{1^{y_1} 2^{y_2} \cdots k^{y_k}\}$ having exactly $i$ inversions. -/
def invCount {k : ℕ} (y : Fin k → ℕ) (i : ℕ) : ℕ :=
  #{w ∈ multisetPerms y | #(Finset.univ.inversions w) = i}

/-- Definitional expansion of `invCount y i`. -/
theorem invCount_def {k : ℕ} (y : Fin k → ℕ) (i : ℕ) :
    invCount y i = #{w ∈ multisetPerms y | #(Finset.univ.inversions w) = i} := rfl

/-- For $i > \sum_{1 \le r < s \le k} y_r y_s$, no multiset permutation has $i$ inversions, so
$\mathrm{inv}(y_1, \dots, y_k; i) = 0$. -/
theorem invCount_eq_zero_of_maxInversions_lt {k : ℕ} (y : Fin k → ℕ) {i : ℕ}
    (hi : maxInversions y < i) : invCount y i = 0 := by
  rw [invCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hcard
  have hle := card_inversions_le_maxInversions hw
  omega

private def consWord {m k : ℕ} (r : Fin k) (u' : Fin m → Fin k) : Fin (m + 1) → Fin k :=
  Fin.cons r u'

private lemma card_inversions_comp_cast {m n : ℕ} (h : m = n) {β : Type*} [LinearOrder β]
    (u : Fin n → β) :
    #(Finset.univ.inversions (u ∘ Fin.cast h)) = #(Finset.univ.inversions u) := by
  subst h
  rfl

private lemma card_filter_comp_cast {p q : ℕ} (h : p = q) {α : Type*} (u : Fin q → α)
    (P : α → Prop) [DecidablePred P] :
    #{a : Fin p | P ((u ∘ Fin.cast h) a)} = #{b : Fin q | P (u b)} := by
  subst h
  rfl

private lemma card_univ_inversions_cons {m k : ℕ} (r : Fin k) (u' : Fin m → Fin k) :
    #(Finset.univ.inversions (consWord r u')) =
      #{j : Fin m | u' j < r} + #(Finset.univ.inversions u') := by
  have h := Finset.card_univ_inversions_eq_comp_succAbove (consWord r u') 0
  have hsucc : (consWord r u') ∘ (0 : Fin (m + 1)).succAbove = u' := by
    ext j; rfl
  have hzero : #{i : Fin (m + 1) | i < 0 ∧ consWord r u' 0 < consWord r u' i} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    exact absurd hi.1 (Fin.not_lt_zero i)
  have hpos : #{j : Fin (m + 1) | 0 < j ∧ consWord r u' j < consWord r u' 0} =
      #{j : Fin m | u' j < r} := by
    have heq : (Finset.univ.filter fun j : Fin (m + 1) ↦
          0 < j ∧ consWord r u' j < consWord r u' 0) =
        (Finset.univ.filter fun j : Fin m ↦ u' j < r).image Fin.succ := by
      ext j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · simp
      · simp [consWord, Fin.succ_pos]
    rw [heq, Finset.card_image_of_injective _ (Fin.succ_injective m)]
  rw [h, hsucc, hzero, hpos, add_zero, Nat.add_comm]

private lemma card_filter_cons_eq {m k : ℕ} (r : Fin k) (u' : Fin m → Fin k) (s : Fin k) :
    #{b : Fin (m + 1) | consWord r u' b = s} =
      (if r = s then 1 else 0) + #{j : Fin m | u' j = s} := by
  by_cases hrs : r = s
  · subst hrs
    have heq : (Finset.univ.filter fun b : Fin (m + 1) ↦ consWord r u' b = r) =
        insert 0 ((Finset.univ.filter fun j : Fin m ↦ u' j = r).image Fin.succ) := by
      ext b
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image, Fin.succ_ne_zero, and_false, exists_false, or_false]
        exact iff_true_intro rfl
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.succ_ne_zero, Finset.mem_image, Fin.succ_inj, exists_eq_right, false_or]
        rfl
    rw [heq, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
      Finset.card_image_of_injective _ (Fin.succ_injective m)]
    simp [Nat.add_comm]
  · have heq : (Finset.univ.filter fun b : Fin (m + 1) ↦ consWord r u' b = s) =
        (Finset.univ.filter fun j : Fin m ↦ u' j = s).image Fin.succ := by
      ext b
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Fin.succ_ne_zero, and_false, exists_false]
        exact iff_false_intro hrs
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Fin.succ_inj, exists_eq_right]
        rfl
    rw [heq, Finset.card_image_of_injective _ (Fin.succ_injective m)]
    simp [hrs]

private lemma card_filter_lt_of_mem_multisetPerms {k : ℕ} {y' : Fin k → ℕ}
    {w' : Fin (∑ t, y' t) → Fin k} (hw' : w' ∈ multisetPerms y') (r : Fin k) :
    #{a : Fin (∑ t, y' t) | w' a < r} = ∑ j ∈ Finset.univ with j < r, y' j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := w') (t := Finset.univ.filter fun j : Fin k ↦ j < r)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hfilt : ((Finset.univ.filter fun a : Fin (∑ t, y' t) ↦ w' a < r).filter
          fun a : Fin (∑ t, y' t) ↦ w' a = j) =
        Finset.univ.filter fun a : Fin (∑ t, y' t) ↦ w' a = j := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hj, h⟩⟩
    have hcard_eq :
        #((Finset.univ.filter fun a : Fin (∑ t, y' t) ↦ w' a < r).filter
          fun a : Fin (∑ t, y' t) ↦ w' a = j) =
        #{a : Fin (∑ t, y' t) | w' a = j} := congrArg Finset.card hfilt
    rw [hcard_eq, mem_multisetPerms_iff.mp hw' j]
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩

private lemma sum_update_sub_one {k : ℕ} (y : Fin k → ℕ) {r : Fin k} (hr : 0 < y r)
    {m : ℕ} (hn : ∑ t : Fin k, y t = m + 1) :
    ∑ t : Fin k, Function.update y r (y r - 1) t = m := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ r), ← Finset.erase_eq]
  have hsplit := Finset.add_sum_erase Finset.univ y (Finset.mem_univ r)
  omega

private lemma sum_multisetPerms_pascal {R : Type*} [CommSemiring R] (q : R) {k m : ℕ}
    (y : Fin k → ℕ) (hn : ∑ t : Fin k, y t = m + 1) :
    (∑ w ∈ multisetPerms y, q ^ #(Finset.univ.inversions w)) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ 0 < y r),
        q ^ (∑ j ∈ Finset.univ with j < r, y j) *
          ∑ w' ∈ multisetPerms (Function.update y r (y r - 1)),
            q ^ #(Finset.univ.inversions w') := by
  classical
  let P : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ 0 < y r
  let y' : Fin k → Fin k → ℕ := fun r ↦ Function.update y r (y r - 1)
  have hsum_y' : ∀ r : Fin k, 0 < y r → ∑ t : Fin k, y' r t = m :=
    fun r hr ↦ sum_update_sub_one y hr hn
  let fwd : (Σ r : Fin k, Fin (∑ t, y' r t) → Fin k) → (Fin (∑ t, y t) → Fin k) := fun p ↦
    if hr : 0 < y p.1 then
      (consWord p.1 (p.2 ∘ Fin.cast (hsum_y' p.1 hr).symm)) ∘ Fin.cast hn
    else fun _ ↦ p.1
  let bwd : (Fin (∑ t, y t) → Fin k) → (Σ r : Fin k, Fin (∑ t, y' r t) → Fin k) := fun w ↦
    let u : Fin (m + 1) → Fin k := w ∘ Fin.cast hn.symm
    let r : Fin k := u 0
    if hr : 0 < y r then ⟨r, (u ∘ Fin.succ) ∘ Fin.cast (hsum_y' r hr)⟩
    else ⟨r, fun _ ↦ r⟩
  have hbij :
      (∑ p ∈ P.sigma (fun r ↦ multisetPerms (y' r)), q ^ #(Finset.univ.inversions (fwd p))) =
        ∑ w ∈ multisetPerms y, q ^ #(Finset.univ.inversions w) := by
    refine Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ ?_
    · rintro ⟨r, w'⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, P] at hp
      rcases hp with ⟨hr, hw'⟩
      have hfwd : fwd ⟨r, w'⟩ =
          (consWord r (w' ∘ Fin.cast (hsum_y' r hr).symm)) ∘ Fin.cast hn := by
        simp only [fwd, hr, ↓reduceDIte]
      rw [mem_multisetPerms_iff]
      intro s
      rw [hfwd, card_filter_comp_cast hn (consWord r (w' ∘ Fin.cast (hsum_y' r hr).symm)) (· = s),
        card_filter_cons_eq,
        card_filter_comp_cast (hsum_y' r hr).symm w' (· = s),
        mem_multisetPerms_iff.mp hw' s]
      by_cases hrs : r = s
      · subst hrs
        simp only [↓reduceIte, y', Function.update_self]
        omega
      · simp [y', hrs, Function.update_of_ne (Ne.symm hrs)]
    · intro w hw
      let u : Fin (m + 1) → Fin k := w ∘ Fin.cast hn.symm
      let r : Fin k := u 0
      have hcount : ∀ s : Fin k, #{b : Fin (m + 1) | u b = s} = y s := by
        intro s
        have hc := card_filter_comp_cast hn.symm w (· = s)
        simpa [u, mem_multisetPerms_iff.mp hw s] using hc
      have hr : 0 < y r := by
        rw [← hcount r]
        exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩
      have hbwd : bwd w = ⟨r, (u ∘ Fin.succ) ∘ Fin.cast (hsum_y' r hr)⟩ := by
        simp only [bwd, u, r, hr, ↓reduceDIte]
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, P, hbwd]
      refine ⟨hr, mem_multisetPerms_iff.mpr fun s ↦ ?_⟩
      have hcons_u : consWord r (u ∘ Fin.succ) = u := Fin.cons_self_tail u
      have hs_eq := hcount s
      rw [← hcons_u, card_filter_cons_eq] at hs_eq
      rw [card_filter_comp_cast (hsum_y' r hr) (u ∘ Fin.succ) (· = s)]
      by_cases hrs : r = s
      · subst hrs
        simp only [↓reduceIte] at hs_eq
        simp only [y', Function.update_self]
        omega
      · simp only [hrs, ↓reduceIte, zero_add] at hs_eq
        simp only [y', Function.update_of_ne (Ne.symm hrs), hs_eq]
    · rintro ⟨r, w'⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, P] at hp
      rcases hp with ⟨hr, _⟩
      have hfwd : fwd ⟨r, w'⟩ =
          (consWord r (w' ∘ Fin.cast (hsum_y' r hr).symm)) ∘ Fin.cast hn := by
        simp only [fwd, hr, ↓reduceDIte]
      have hu : fwd ⟨r, w'⟩ ∘ Fin.cast hn.symm =
          consWord r (w' ∘ Fin.cast (hsum_y' r hr).symm) := by
        ext b; simp [hfwd]
      generalize hr'_def : (fwd ⟨r, w'⟩ ∘ Fin.cast hn.symm) 0 = r'
      have hr' : r' = r := by
        rw [← hr'_def, hu]
        rfl
      have hpos' : 0 < y r' := by rwa [hr']
      have hpos0 : 0 < y ((fwd ⟨r, w'⟩ ∘ Fin.cast hn.symm) 0) := by rwa [hr'_def]
      have hbwd : bwd (fwd ⟨r, w'⟩) =
          ⟨r', ((fwd ⟨r, w'⟩ ∘ Fin.cast hn.symm) ∘ Fin.succ) ∘
            Fin.cast (hsum_y' r' hpos')⟩ := by
        simp only [bwd, hpos0, ↓reduceDIte]
        exact Sigma.ext hr'_def (by subst hr'_def; exact HEq.rfl)
      rw [hbwd]
      refine Sigma.ext hr' ?_
      subst hr'
      apply Function.hfunext rfl
      intro a₁ a₂ ha
      obtain rfl : a₁ = a₂ := eq_of_heq ha
      refine heq_of_eq ?_
      simp only [Function.comp_apply, hu, consWord, Fin.cons_succ, Fin.cast_cast,
        Fin.cast_eq_self]
    · intro w hw
      let u : Fin (m + 1) → Fin k := w ∘ Fin.cast hn.symm
      let r : Fin k := u 0
      have hcount : #{b : Fin (m + 1) | u b = r} = y r := by
        have hc := card_filter_comp_cast hn.symm w (· = r)
        simpa [u, mem_multisetPerms_iff.mp hw r] using hc
      have hr : 0 < y r := by
        rw [← hcount]
        exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩
      have hbwd : bwd w = ⟨r, (u ∘ Fin.succ) ∘ Fin.cast (hsum_y' r hr)⟩ := by
        simp only [bwd, u, r, hr, ↓reduceDIte]
      have hfwd : fwd (bwd w) =
          (consWord r (((u ∘ Fin.succ) ∘ Fin.cast (hsum_y' r hr)) ∘
            Fin.cast (hsum_y' r hr).symm)) ∘ Fin.cast hn := by
        rw [hbwd]; simp only [fwd, hr, ↓reduceDIte]
      rw [hfwd]
      funext a
      have htail : ((u ∘ Fin.succ) ∘ Fin.cast (hsum_y' r hr)) ∘
          Fin.cast (hsum_y' r hr).symm = u ∘ Fin.succ := by
        funext j; rfl
      have hcons_u : consWord r (u ∘ Fin.succ) = u := Fin.cons_self_tail u
      simp only [Function.comp_apply, htail, hcons_u, u, Fin.cast_cast, Fin.cast_eq_self]
    · rintro ⟨r, _⟩ _
      rfl
  rw [← hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w' hw' ↦ ?_
  have hfwd : fwd ⟨r, w'⟩ =
      (consWord r (w' ∘ Fin.cast (hsum_y' r hr).symm)) ∘ Fin.cast hn := by
    simp only [fwd, hr, ↓reduceDIte]
  have hlt_eq : (∑ j ∈ Finset.univ with j < r, y' r j) = ∑ j ∈ Finset.univ with j < r, y j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≠ r := ne_of_lt (Finset.mem_filter.mp hj).2
    simp [y', hjr]
  rw [hfwd, card_inversions_comp_cast hn, card_univ_inversions_cons,
    card_filter_comp_cast (hsum_y' r hr).symm w' (· < r),
    card_inversions_comp_cast (hsum_y' r hr).symm,
    card_filter_lt_of_mem_multisetPerms hw' r, hlt_eq, pow_add]

private lemma sum_multisetPerms_pow_inversions {R : Type*} [CommSemiring R] (q : R)
    {k : ℕ} (y : Fin k → ℕ) :
    (∑ w ∈ multisetPerms y, q ^ #(Finset.univ.inversions w)) = qMultinomial q y := by
  suffices h : ∀ n : ℕ, ∀ y : Fin k → ℕ, ∑ r : Fin k, y r = n →
      (∑ w ∈ multisetPerms y, q ^ #(Finset.univ.inversions w)) = qMultinomial q y from
    h (∑ r : Fin k, y r) y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hn
    cases n with
    | zero =>
      have hy0 : y = 0 := funext fun r ↦
        Finset.sum_eq_zero_iff.mp hn r (Finset.mem_univ r)
      subst hy0
      rw [multisetPerms_zero, Finset.sum_singleton, qMultinomial_zero]
      have hinv0 : (Finset.univ.inversions
          (fun i : Fin (∑ r : Fin k, (0 : Fin k → ℕ) r) ↦
            (Fin.elim0 (Fin.cast (by simp) i) : Fin k))) = ∅ := by
        ext ⟨a, _⟩
        have ha := a.isLt
        simp at ha
      rw [hinv0, Finset.card_empty, pow_zero]
    | succ m =>
      rw [sum_multisetPerms_pascal q y hn, qMultinomial_pascal q y (by omega)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [ih m (Nat.lt_succ_self m) (Function.update y r (y r - 1))
        (sum_update_sub_one y hr hn)]

/-- MacMahon's inversion generating function (Section 1, Eq. `\eqref{invgf}`):
$\sum_{i=0}^{M} \mathrm{inv}(y_1, \dots, y_k; i)\, q^i =
\binom{y_1 + \cdots + y_k}{y_1, \dots, y_k}_q$, where $M = \sum_{1 \le r < s \le k} y_r y_s$. -/
theorem sum_invCount_mul_pow {R : Type*} [CommSemiring R] (q : R) {k : ℕ} (y : Fin k → ℕ) :
    ∑ i ∈ Finset.range (maxInversions y + 1), (invCount y i : R) * q ^ i =
      qMultinomial q y := by
  have hfib : (∑ i ∈ Finset.range (maxInversions y + 1), (invCount y i : R) * q ^ i) =
      ∑ i ∈ Finset.range (maxInversions y + 1),
        ∑ w ∈ multisetPerms y with #(Finset.univ.inversions w) = i,
          q ^ #(Finset.univ.inversions w) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_i :
        (∑ w ∈ multisetPerms y with #(Finset.univ.inversions w) = i,
          q ^ #(Finset.univ.inversions w)) =
        ∑ _w ∈ multisetPerms y with #(Finset.univ.inversions _w) = i, q ^ i := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hw' : #(Finset.univ.inversions w) = i := (Finset.mem_filter.mp hw).2
      rw [hw']
    rw [hsum_i, Finset.sum_const, nsmul_eq_mul, invCount]
  rw [hfib, Finset.sum_fiberwise_of_maps_to, sum_multisetPerms_pow_inversions]
  intro w hw
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (card_inversions_le_maxInversions hw))

/-- Polynomial form of MacMahon's inversion generating function over any commutative ring `R`:
$\sum_{i=0}^{M} \mathrm{inv}(y_1, \dots, y_k; i)\, X^i =
\binom{y_1 + \cdots + y_k}{y_1, \dots, y_k}_X$ in $R[X]$. -/
theorem sum_invCount_mul_X_pow (R : Type*) [CommRing R] {k : ℕ} (y : Fin k → ℕ) :
    ∑ i ∈ Finset.range (maxInversions y + 1), (invCount y i : R[X]) * Polynomial.X ^ i =
      polyQMultinomial R y := by
  have hmonic : (∏ i : Fin k, QAnalogue.polyQFactorial R (y i)).Monic := by
    induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
    | empty => exact Polynomial.monic_one
    | cons a s _ ih =>
      rw [Finset.prod_cons]
      exact Polynomial.Monic.mul (QAnalogue.monic_polyQFactorial R (y a)) ih
  refine hmonic.isRegular.right ?_
  calc
    (∑ i ∈ Finset.range (maxInversions y + 1), (invCount y i : R[X]) * Polynomial.X ^ i) *
        ∏ i : Fin k, QAnalogue.polyQFactorial R (y i)
      = qMultinomial (Polynomial.X : R[X]) y *
          ∏ i : Fin k, QAnalogue.qFactorial (Polynomial.X : R[X]) (y i) := by
        rw [sum_invCount_mul_pow]
        simp_rw [QAnalogue.polyQFactorial_def]
    _ = QAnalogue.qFactorial (Polynomial.X : R[X]) (∑ i : Fin k, y i) :=
        qMultinomial_mul_prod_qFactorial (Polynomial.X : R[X]) y
    _ = QAnalogue.polyQFactorial R (∑ i : Fin k, y i) :=
        (QAnalogue.polyQFactorial_def R (∑ i : Fin k, y i)).symm
    _ = polyQMultinomial R y * ∏ i : Fin k, QAnalogue.polyQFactorial R (y i) :=
        (polyQMultinomial_mul_prod_polyQFactorial R y).symm

private lemma qBinom_zero_left_of_le {n m : ℕ} (h : m ≤ n) :
    QAnalogue.qBinom (0 : ℤ) n m = 1 := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    exact QAnalogue.qBinom_zero_right 0 0
  | succ n ih =>
    cases m with
    | zero => exact QAnalogue.qBinom_zero_right 0 (n + 1)
    | succ m =>
      rw [QAnalogue.qBinom_succ_succ, zero_pow (Nat.succ_ne_zero m), zero_mul, zero_add]
      exact ih (Nat.le_of_succ_le_succ h)

private lemma qMultinomial_zero_left {k : ℕ} (y : Fin k → ℕ) :
    qMultinomial (0 : ℤ) y = 1 := by
  induction k with
  | zero => exact qMultinomial_zero_len 0 y
  | succ k ih =>
    rw [qMultinomial_succ_len, ih]
    have hle : y 0 ≤ ∑ i : Fin (k + 1), y i := by
      rw [Fin.sum_univ_succ]
      exact Nat.le_add_right _ _
    rw [qBinom_zero_left_of_le hle, one_mul]

/-- There is a unique permutation of the multiset $\{1^{y_1} \cdots k^{y_k}\}$ with $0$ inversions
(namely the nondecreasing word $1^{y_1} 2^{y_2} \cdots k^{y_k}$), so
$\mathrm{inv}(y_1, \dots, y_k; 0) = 1$. -/
theorem invCount_zero {k : ℕ} (y : Fin k → ℕ) : invCount y 0 = 1 := by
  have heval := congrArg (Polynomial.evalRingHom (0 : ℤ)) (sum_invCount_mul_X_pow ℤ y)
  rw [map_sum, Polynomial.coe_evalRingHom, eval_polyQMultinomial, qMultinomial_zero_left] at heval
  have hsum : (∑ i ∈ Finset.range (maxInversions y + 1),
      ((invCount y i : ℤ[X]) * Polynomial.X ^ i).eval 0) = (invCount y 0 : ℤ) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  rw [hsum] at heval
  exact Int.ofNat.inj heval

/-- There is a unique permutation of the multiset $\{1^{y_1} \cdots k^{y_k}\}$ achieving the
maximum number $M = \sum_{1 \le r < s \le k} y_r y_s$ of inversions (namely the nonincreasing
word $k^{y_k} \cdots 2^{y_2} 1^{y_1}$), so $\mathrm{inv}(y_1, \dots, y_k; M) = 1$. -/
theorem invCount_maxInversions {k : ℕ} (y : Fin k → ℕ) :
    invCount y (maxInversions y) = 1 := by
  have hcoeff := congrArg (Polynomial.lcoeff ℤ (maxInversions y)) (sum_invCount_mul_X_pow ℤ y)
  rw [map_sum] at hcoeff
  change (∑ i ∈ Finset.range (maxInversions y + 1),
      ((invCount y i : ℤ[X]) * Polynomial.X ^ i).coeff (maxInversions y)) =
    (polyQMultinomial ℤ y).coeff (maxInversions y) at hcoeff
  have hrhs : (polyQMultinomial ℤ y).coeff (maxInversions y) = 1 := by
    rw [← natDegree_polyQMultinomial ℤ y]
    exact (monic_polyQMultinomial ℤ y).coeff_natDegree
  rw [hrhs] at hcoeff
  have hsum : (∑ i ∈ Finset.range (maxInversions y + 1),
      ((invCount y i : ℤ[X]) * Polynomial.X ^ i).coeff (maxInversions y)) =
      (invCount y (maxInversions y) : ℤ) := by
    rw [Finset.sum_eq_single (maxInversions y)]
    · simp
    · intro i _ hi
      have hcast : (invCount y i : ℤ[X]) = Polynomial.C (invCount y i : ℤ) := by simp
      rw [hcast, Polynomial.coeff_C_mul_X_pow]
      simp [Ne.symm hi]
    · intro hm
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hm
  rw [hsum] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- Summing the inversion counts over $0 \le i \le \sum_{r < s} y_r y_s$ gives the ordinary
multinomial coefficient (Section 1, Eq. `\eqref{numinv}`):
$\sum_{i=0}^{M} \mathrm{inv}(y_1, \dots, y_k; i) = \binom{y_1 + \cdots + y_k}{y_1, \dots, y_k}$. -/
theorem sum_invCount {k : ℕ} (y : Fin k → ℕ) :
    ∑ i ∈ Finset.range (maxInversions y + 1), invCount y i =
      Nat.multinomial Finset.univ y := by
  simpa using sum_invCount_mul_pow (1 : ℕ) y

/-- The total number of permutations of the multiset $\{1^{y_1} 2^{y_2} \cdots k^{y_k}\}$ equals the
multinomial coefficient $\binom{y_1 + \cdots + y_k}{y_1, \dots, y_k}$. -/
theorem card_multisetPerms {k : ℕ} (y : Fin k → ℕ) :
    #(multisetPerms y) = Nat.multinomial Finset.univ y := by
  rw [← sum_invCount y]
  have hfib : ∑ i ∈ Finset.range (maxInversions y + 1), invCount y i =
      ∑ i ∈ Finset.range (maxInversions y + 1),
        #{w ∈ multisetPerms y | #(Finset.univ.inversions w) = i} := rfl
  rw [hfib, ← Finset.card_eq_sum_card_fiberwise]
  intro w hw
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (card_inversions_le_maxInversions hw))

/-- Farsi's noncommutative $q$-multinomial expansion expressed via inversion counts (Section 2.3,
Eq. `\eqref{convert}`): if $x_j x_i = q x_i x_j$ whenever $i < j$, then
$(x_1 + \cdots + x_k)^n = \sum_{y \in \mathscr{C}_k(n)}
\left(\sum_{i=0}^{M(y)} \mathrm{inv}(y_1, \dots, y_k; i)\, q^i\right)
x_1^{y_1} \cdots x_k^{y_k}$. -/
theorem farsi_macMahon_expansion {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {k : ℕ} (q : R) (x : Fin k → A)
    (hx : ∀ i j : Fin k, i < j → x j * x i = q • (x i * x j)) (n : ℕ) :
    (∑ i : Fin k, x i) ^ n =
      ∑ y ∈ weakCompFinset k n,
        (∑ i ∈ Finset.range (maxInversions y + 1), (invCount y i : R) * q ^ i) •
          orderedMonomial x y := by
  rw [farsi_qMultinomial_pow q x hx n]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [sum_invCount_mul_pow q y]

/-- Explicit inversion counts for permutations of $\{1, 2, 3\}$ (Section 2.2, Table 2):
$\binom{3}{1,1,1}_q = 1 + 2q + 2q^2 + q^3$, so $\mathrm{inv}(1,1,1; 0) = 1$,
$\mathrm{inv}(1,1,1; 1) = 2$, $\mathrm{inv}(1,1,1; 2) = 2$, and $\mathrm{inv}(1,1,1; 3) = 1$. -/
theorem invCount_one_one_one :
    invCount (![1, 1, 1] : Fin 3 → ℕ) 0 = 1 ∧
      invCount (![1, 1, 1] : Fin 3 → ℕ) 1 = 2 ∧
      invCount (![1, 1, 1] : Fin 3 → ℕ) 2 = 2 ∧
      invCount (![1, 1, 1] : Fin 3 → ℕ) 3 = 1 := by
  let y : Fin 3 → ℕ := ![1, 1, 1]
  have hmax : maxInversions y = 3 := by decide
  have h0 : invCount y 0 = 1 := invCount_zero y
  have h3 : invCount y 3 = 1 := by simpa [hmax] using invCount_maxInversions y
  have hsum1 := sum_invCount y
  have hmult : Nat.multinomial Finset.univ y = 6 := by decide
  rw [hmax, hmult, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h0, h3] at hsum1
  zify at hsum1
  have hsum_neg := sum_invCount_mul_pow (-1 : ℤ) y
  have hqneg : qMultinomial (-1 : ℤ) y = 0 := by
    simp [y, qMultinomial_succ_len, QAnalogue.qInt_succ]
  rw [hmax, hqneg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h0, h3] at hsum_neg
  norm_num at hsum_neg
  dsimp only [y] at hsum1 hsum_neg
  exact ⟨h0, by omega, by omega, h3⟩

end MacMahon

end Papers.arxiv_2409_05788
