module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Free
public import Mathlib.Data.Fin.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import PaperLib.Combinatorics.Words.Lyndon
public import Papers.arxiv_2406_02526.CulturedSets
public import TauCeti.Algebra.Lie.Free.Grading

/-!
# Chen–Fox–Lyndon and Shirshov–Witt Basis over $\mathbb{Z}$

This module isolates the Lyndon–Shirshov–Witt standard bracketing and unit upper-triangularity
theorem needed for Magnus's lower central theorem in `Papers.arxiv_2406_02526.MagnusNilpotent`.

## Main declarations

- `freeLieIntToFreeAlg`: canonical Lie homomorphism $\mathrm{Lie}_{\mathbb{Z}}(n) \to
  \boldsymbol{A}$.
- `freeLieIntToFreeAlg_eq_zero_of_homogeneous`: injectivity on each homogeneous degree over
  $\mathbb{Z}$.

## Source correspondence

- §7 of `sim-1.tex` (citing Serre, Part I, Ch. IV).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_02526

section LyndonShirshovWitt

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma list_prefix_le {α : Type*} [LinearOrder α] {u w : List α} (h : u <+: w) : u ≤ w := by
  rcases h with ⟨t, rfl⟩
  induction u with
  | nil => exact le_of_not_gt fun hgt ↦ by cases (List.lt_iff_lex_lt _ _).mp hgt
  | cons a u ih => exact List.cons_le_cons a ih

private lemma list_append_lt_of_lt_not_prefix {α : Type*} [LinearOrder α] {u v : List α}
    (hlt : u < v) (hnp : ¬ u <+: v) (t : List α) : u ++ t < v := by
  induction u generalizing v with
  | nil => exact (hnp List.nil_prefix).elim
  | cons a u ih =>
    rcases v with _ | ⟨b, v⟩
    · cases (List.lt_iff_lex_lt _ _).mp hlt
    · have hlex : List.Lex (· < ·) (a :: u) (b :: v) := (List.lt_iff_lex_lt _ _).mp hlt
      rw [List.cons_append]
      change List.Lex (· < ·) (a :: (u ++ t)) (b :: v)
      cases hlex with
      | rel hab => exact List.Lex.rel hab
      | cons hrest =>
        exact List.Lex.cons (ih hrest fun hp ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))

private lemma list_append_lt_append_left {α : Type*} [LinearOrder α] (u : List α)
    {r s : List α} (h : r < s) : u ++ r < u ++ s :=
  List.Lex.append_left (· < ·) h u

private lemma list_append_lt_append_right_of_length_eq {α : Type*} [LinearOrder α]
    {u v : List α} (hlen : u.length = v.length) (t : List α) (h : u < v) : u ++ t < v ++ t :=
  lt_of_lt_of_le (list_append_lt_of_lt_not_prefix h (fun ⟨r, hr⟩ ↦ by
    have hl := congrArg List.length hr; rw [List.length_append] at hl
    have hr0 : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst hr0; rw [List.append_nil] at hr; exact lt_irrefl _ (hr ▸ h)) t) (list_prefix_le ⟨t, rfl⟩)

private lemma list_append_le_append {α : Type*} [LinearOrder α]
    {u₁ u₂ v₁ v₂ : List α} (hlu : u₁.length = u₂.length) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    u₁ ++ v₁ ≤ u₂ ++ v₂ ∧ (u₁ ++ v₁ = u₂ ++ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂) := by
  refine ⟨?_, ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩⟩
  · rcases eq_or_lt_of_le hu with rfl | hlt
    · rcases eq_or_lt_of_le hv with rfl | hltv
      · exact le_rfl
      · exact (list_append_lt_append_left u₁ hltv).le
    · exact (lt_of_lt_of_le (list_append_lt_append_right_of_length_eq hlu v₁ hlt)
        (by rcases eq_or_lt_of_le hv with rfl | hltv
            · exact le_rfl
            · exact (list_append_lt_append_left u₂ hltv).le)).le
  · have hu_eq : u₁ = u₂ := by
      have ht := congrArg (List.take u₁.length) heq
      rwa [List.take_left, hlu, List.take_left] at ht
    subst hu_eq
    exact ⟨rfl, List.append_cancel_left heq⟩

private theorem isLyndon_iff_lt_proper_suffix {α : Type*} [LinearOrder α] {w : List α} :
    w.IsLyndon ↔ w ≠ [] ∧ ∀ u v, u ≠ [] → v ≠ [] → w = u ++ v → w < v := by
  rw [List.isLyndon_iff_lt_suffix_append]
  refine ⟨fun ⟨hne, hrot⟩ ↦ ⟨hne, fun u v hu hv hw ↦ ?_⟩,
    fun ⟨hne, hsuf⟩ ↦ ⟨hne, fun u v hu hv hw ↦ ?_⟩⟩
  · have hlt_rot : w < v ++ u := hrot u v hu hv hw
    have hw_lynd : w.IsLyndon := List.isLyndon_iff_lt_suffix_append.mpr ⟨hne, hrot⟩
    by_contra hnot
    have hle : v ≤ w := not_lt.mp hnot
    have hne_vw : v ≠ w := fun hvw ↦ by
      have hl := congrArg List.length hw; rw [← hvw, List.length_append] at hl
      exact hu (List.length_eq_zero_iff.mp (by omega))
    have hnp : ¬ v <+: w := fun hp ↦
      hw_lynd.isBifixFree v ⟨hv, (by
        have hl := congrArg List.length hw; rw [List.length_append] at hl
        have := List.length_pos_of_ne_nil hu; omega), hp, ⟨u, hw.symm⟩⟩
    exact lt_asymm hlt_rot (list_append_lt_of_lt_not_prefix (lt_of_le_of_ne hle hne_vw) hnp u)
  · exact lt_of_lt_of_le (hsuf u v hu hv hw) (list_prefix_le ⟨u, rfl⟩)

private theorem isLyndon_append {α : Type*} [LinearOrder α] {u v : List α}
    (hu : u.IsLyndon) (hv : v.IsLyndon) (huv : u < v) : (u ++ v).IsLyndon := by
  have huv_lt_v : u ++ v < v := by
    by_cases hp : u <+: v
    · rcases hp with ⟨r, hr⟩
      have hr_ne : r ≠ [] := fun hr0 ↦ by
        rw [hr0, List.append_nil] at hr; exact lt_irrefl _ (hr ▸ huv)
      have hv_lt_r := (isLyndon_iff_lt_proper_suffix.mp hv).2 u r hu.ne_nil hr_ne hr.symm
      rw [← hr]
      exact list_append_lt_append_left u (by rwa [hr])
    · exact list_append_lt_of_lt_not_prefix huv hp v
  refine isLyndon_iff_lt_proper_suffix.mpr ⟨List.append_ne_nil_of_left_ne_nil hu.ne_nil v, ?_⟩
  intro x s hx hs heq
  by_cases hlen : x.length < u.length
  · have hx_eq : x = u.take x.length := by
      have h1 := congrArg (List.take u.length) heq
      rw [List.take_left] at h1
      have h1' : u = x ++ s.take (u.length - x.length) := by
        rwa [List.take_append, List.take_of_length_le hlen.le] at h1
      have h2 := congrArg (List.take x.length) h1'
      have h3 : List.take x.length (x ++ s.take (u.length - x.length)) = x := List.take_left
      exact (h2.trans h3).symm
    let u₂ := u.drop x.length
    have hu_split : u = x ++ u₂ := by conv_lhs => rw [← List.take_append_drop x.length u, ← hx_eq]
    have hu₂_ne : u₂ ≠ [] := fun h0 ↦ by
      have hl := congrArg List.length h0; simp only [u₂, List.length_drop, List.length_nil] at hl
      omega
    have hs_eq : s = u₂ ++ v := by
      rw [hu_split, List.append_assoc] at heq; exact (List.append_cancel_left heq).symm
    have hu_lt_u₂ : u < u₂ := (isLyndon_iff_lt_proper_suffix.mp hu).2 x u₂ hx hu₂_ne hu_split
    have hnp_u₂ : ¬ u <+: u₂ := fun ⟨r, hr⟩ ↦ by
      have hl := congrArg List.length hr
      have hxu : 1 ≤ x.length := List.length_pos_of_ne_nil hx
      simp only [u₂, List.length_drop, List.length_append] at hl; omega
    rw [hs_eq]
    exact lt_of_lt_of_le (list_append_lt_of_lt_not_prefix hu_lt_u₂ hnp_u₂ v)
      (list_prefix_le ⟨v, rfl⟩)
  · by_cases heq_len : x.length = u.length
    · have hx_eq : x = u := by
        have ht := congrArg (List.take u.length) heq
        rw [List.take_left, ← heq_len, List.take_left] at ht; exact ht.symm
      subst hx_eq; have hs_eq : s = v := (List.append_cancel_left heq).symm; rwa [hs_eq]
    · have hgt : u.length < x.length := by omega
      let v₁ := x.drop u.length
      have hx_split : x = u ++ v₁ := by
        have ht := congrArg (List.take u.length) heq
        rw [List.take_left, List.take_append_of_le_length hgt.le] at ht
        simpa [ht.symm, v₁] using (List.take_append_drop u.length x).symm
      have hv₁_ne : v₁ ≠ [] := fun h0 ↦ by
        have hl := congrArg List.length h0; simp only [v₁, List.length_drop, List.length_nil] at hl
        omega
      have hv_split : v = v₁ ++ s := by
        rw [hx_split, List.append_assoc] at heq; exact List.append_cancel_left heq
      exact huv_lt_v.trans ((isLyndon_iff_lt_proper_suffix.mp hv).2 v₁ s hv₁_ne hs hv_split)

private def nonemptySuffixes {α : Type*} [DecidableEq α] (x : List α) : Finset (List α) :=
  (Finset.Icc 1 x.length).image fun k ↦ x.drop (x.length - k)

private lemma nonemptySuffixes_nonempty {α : Type*} [DecidableEq α] {x : List α} (hx : x ≠ []) :
    (nonemptySuffixes x).Nonempty :=
  ⟨x, Finset.mem_image.mpr ⟨x.length, Finset.mem_Icc.mpr
    ⟨List.length_pos_of_ne_nil hx, le_rfl⟩, by simp⟩⟩

private lemma mem_nonemptySuffixes_iff {α : Type*} [DecidableEq α] {x s : List α} :
    s ∈ nonemptySuffixes x ↔ s ≠ [] ∧ s <:+ x := by
  simp only [nonemptySuffixes, Finset.mem_image, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, ⟨hk1, hkx⟩, rfl⟩
    refine ⟨fun h0 ↦ ?_, List.drop_suffix _ _⟩
    have hl := congrArg List.length h0; simp only [List.length_drop, List.length_nil] at hl; omega
  · rintro ⟨hs, ⟨p, rfl⟩⟩
    refine ⟨s.length, ⟨List.length_pos_of_ne_nil hs, by simp⟩, ?_⟩
    rw [List.length_append, Nat.add_sub_cancel, List.drop_left]

private def minSuffix {α : Type*} [LinearOrder α] (x : List α) (hx : x ≠ []) : List α :=
  (nonemptySuffixes x).min' (nonemptySuffixes_nonempty hx)

private lemma minSuffix_mem {α : Type*} [LinearOrder α] (x : List α) (hx : x ≠ []) :
    minSuffix x hx ≠ [] ∧ minSuffix x hx <:+ x :=
  mem_nonemptySuffixes_iff.mp (Finset.min'_mem _ _)

private lemma minSuffix_le {α : Type*} [LinearOrder α] (x : List α) (hx : x ≠ [])
    {s : List α} (hs_ne : s ≠ []) (hs_suf : s <:+ x) : minSuffix x hx ≤ s :=
  Finset.min'_le _ s (mem_nonemptySuffixes_iff.mpr ⟨hs_ne, hs_suf⟩)

private lemma isLyndon_minSuffix {α : Type*} [LinearOrder α] (x : List α) (hx : x ≠ []) :
    (minSuffix x hx).IsLyndon := by
  obtain ⟨hm_ne, hm_suf⟩ := minSuffix_mem x hx
  refine isLyndon_iff_lt_proper_suffix.mpr ⟨hm_ne, fun u v hu hv hsplit ↦ ?_⟩
  have hle := minSuffix_le x hx hv (List.IsSuffix.trans ⟨u, hsplit.symm⟩ hm_suf)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hl := congrArg List.length hsplit; rw [← heq, List.length_append] at hl
  exact hu (List.length_eq_zero_iff.mp (by omega))

private lemma length_le_minSuffix_of_isLyndon_suffix {α : Type*} [LinearOrder α]
    (x : List α) (hx : x ≠ []) {L : List α} (hL : L.IsLyndon) (hL_suf : L <:+ x) :
    L.length ≤ (minSuffix x hx).length := by
  by_contra hgt
  have hlt_len : (minSuffix x hx).length < L.length := not_le.mp hgt
  obtain ⟨hm_ne, ⟨p, hp⟩⟩ := minSuffix_mem x hx
  rcases hL_suf with ⟨q, hq⟩
  have hxlen1 : x.length = p.length + (minSuffix x hx).length := by
    simpa [List.length_append] using congrArg List.length hp.symm
  have hxlen2 : x.length = q.length + L.length := by
    simpa [List.length_append] using congrArg List.length hq.symm
  have hm_drop : minSuffix x hx = L.drop (L.length - (minSuffix x hx).length) := by
    have hd1 := congrArg (List.drop p.length) hp
    have hd2 := congrArg (List.drop (q.length + (L.length - (minSuffix x hx).length))) hq
    rw [List.drop_left] at hd1
    rw [← List.drop_drop, List.drop_left] at hd2
    rw [show q.length + (L.length - (minSuffix x hx).length) = p.length by omega] at hd2
    exact hd1.trans hd2.symm
  let u := L.take (L.length - (minSuffix x hx).length)
  have hu_ne : u ≠ [] := fun h0 ↦ by
    have hl := congrArg List.length h0; simp only [u, List.length_take, List.length_nil] at hl
    omega
  have hL_lt := (isLyndon_iff_lt_proper_suffix.mp hL).2 u (minSuffix x hx) hu_ne hm_ne
    (by rw [hm_drop]; exact (List.take_append_drop _ L).symm)
  exact not_lt_of_ge (minSuffix_le x hx hL.ne_nil ⟨q, hq⟩) hL_lt

private lemma exists_lyndon_prefix_ge_minSuffix {α : Type*} [LinearOrder α] :
    ∀ (k : ℕ) (y : List α), y.length = k → y ≠ [] →
      ∃ l₁ : List α, l₁.IsLyndon ∧ l₁ <+: y ∧ ∀ hy : y ≠ [], minSuffix y hy ≤ l₁ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro y hy_len hy
    let z := minSuffix y hy
    obtain ⟨hz_ne, ⟨p, hp⟩⟩ := minSuffix_mem y hy
    have hz_pos : 1 ≤ z.length := List.length_pos_of_ne_nil hz_ne
    have hz_len : z.length = (minSuffix y hy).length := rfl
    by_cases hp0 : p = []
    · subst hp0; rw [List.nil_append] at hp
      exact ⟨z, isLyndon_minSuffix y hy, ⟨[], by simpa using hp⟩, fun _ ↦ le_rfl⟩
    · have hplen : p.length < k := by
        have hl := congrArg List.length hp; rw [List.length_append] at hl
        change p.length + z.length = y.length at hl; omega
      obtain ⟨l₁, hl₁_lynd, hl₁_pref, hl₁_ge⟩ := ih p.length hplen p rfl hp0
      refine ⟨l₁, hl₁_lynd, hl₁_pref.trans ⟨z, hp⟩, fun _ ↦ ?_⟩
      have hpz_le : z ≤ minSuffix p hp0 := by
        by_contra hlt
        have hcat : (minSuffix p hp0 ++ z).IsLyndon :=
          isLyndon_append (isLyndon_minSuffix p hp0) (isLyndon_minSuffix y hy) (not_le.mp hlt)
        obtain ⟨hmp_ne, ⟨q, hq⟩⟩ := minSuffix_mem p hp0
        have hle_len := length_le_minSuffix_of_isLyndon_suffix y hy hcat
          ⟨q, by rw [← List.append_assoc, hq, hp]⟩
        rw [List.length_append, ← hz_len] at hle_len
        have hmp_pos : 1 ≤ (minSuffix p hp0).length := List.length_pos_of_ne_nil hmp_ne
        omega
      exact hpz_le.trans (hl₁_ge hp0)

private def stdRight {α : Type*} [LinearOrder α] (w : List α) (hw : 2 ≤ w.length) : List α :=
  minSuffix w.tail (by rcases w with _ | ⟨_, _ | _⟩ <;> simp at hw ⊢)

private def stdLeft {α : Type*} [LinearOrder α] (w : List α) (hw : 2 ≤ w.length) : List α :=
  w.take (w.length - (stdRight w hw).length)

private theorem stdSplit_spec {α : Type*} [LinearOrder α] {w : List α}
    (hlynd : w.IsLyndon) (hw : 2 ≤ w.length) :
    let u := stdLeft w hw
    let v := stdRight w hw
    w = u ++ v ∧ u.IsLyndon ∧ v.IsLyndon ∧ u < v ∧
      1 ≤ u.length ∧ 1 ≤ v.length := by
  have htail_ne : w.tail ≠ [] := by rcases w with _ | ⟨_, _ | _⟩ <;> simp at hw ⊢
  let v := stdRight w hw
  have hv_lynd : v.IsLyndon := isLyndon_minSuffix w.tail htail_ne
  obtain ⟨hv_ne, ⟨p, hp⟩⟩ := minSuffix_mem w.tail htail_ne
  rcases w with _ | ⟨a, t⟩; · simp at hw
  have hv_def : v = minSuffix (a :: t).tail htail_ne := rfl
  rw [← hv_def] at hp
  simp only [List.tail_cons] at hp
  have hv_len_lt : v.length < (a :: t).length := by
    have hl := congrArg List.length hp; rw [List.length_append] at hl
    simp only [List.length_cons]; omega
  have hw_eq_apv : a :: t = (a :: p) ++ v := by rw [List.cons_append, hp]
  have hu_eq : stdLeft (a :: t) hw = a :: p := by
    change (a :: t).take ((a :: t).length - v.length) = a :: p
    have hl : (a :: t).length - v.length = (a :: p).length := by
      have := congrArg List.length hw_eq_apv; rw [List.length_append] at this; omega
    rw [hl, hw_eq_apv, List.take_left]
  let u := a :: p
  have hu_ne : u ≠ [] := List.cons_ne_nil a p
  have hu_lynd : u.IsLyndon := by
    let z := minSuffix u hu_ne
    obtain ⟨hz_ne, ⟨q, hq⟩⟩ := minSuffix_mem u hu_ne
    by_cases hq0 : q = []
    · subst hq0; rw [List.nil_append] at hq
      change minSuffix u hu_ne = u at hq
      rw [← hq]; exact isLyndon_minSuffix u hu_ne
    · exfalso
      have hzv_suf : z ++ v <:+ t := by
        rcases q with _ | ⟨b, q'⟩; · exact (hq0 rfl).elim
        rw [List.cons_append] at hq
        exact ⟨q', by rw [← List.append_assoc, (List.cons.inj hq).2, hp]⟩
      have hv_le_z : v ≤ z := by
        by_contra hlt
        have hzv_lynd : (z ++ v).IsLyndon :=
          isLyndon_append (isLyndon_minSuffix u hu_ne) hv_lynd (not_le.mp hlt)
        have hle_len := length_le_minSuffix_of_isLyndon_suffix t htail_ne hzv_lynd hzv_suf
        rw [List.length_append, show minSuffix t htail_ne = v from hv_def.symm] at hle_len
        have hz_pos : 1 ≤ z.length := List.length_pos_of_ne_nil hz_ne
        omega
      obtain ⟨l₁, _, hl₁_pref, hl₁_ge⟩ := exists_lyndon_prefix_ge_minSuffix u.length u rfl hu_ne
      have hl₁_le_w : l₁ ≤ a :: t := list_prefix_le (hl₁_pref.trans ⟨v, hw_eq_apv.symm⟩)
      have hw_lt_v : a :: t < v :=
        (isLyndon_iff_lt_proper_suffix.mp hlynd).2 u v hu_ne hv_ne hw_eq_apv
      exact not_lt_of_ge hl₁_le_w (hw_lt_v.trans_le (hv_le_z.trans (hl₁_ge hu_ne)))
  have hw_lt_v : a :: t < v :=
    (isLyndon_iff_lt_proper_suffix.mp hlynd).2 u v hu_ne hv_ne hw_eq_apv
  have hu_lt_v : u < v := lt_of_le_of_lt (list_prefix_le ⟨v, hw_eq_apv.symm⟩) hw_lt_v
  exact ⟨by rw [hu_eq]; exact hw_eq_apv, by rw [hu_eq]; exact hu_lynd, hv_lynd,
    by rw [hu_eq]; exact hu_lt_v, by rw [hu_eq]; simp, List.length_pos_of_ne_nil hv_ne⟩

private theorem stdRight_append_eq {α : Type*} [LinearOrder α] {u v : List α}
    (hu : u.IsLyndon) (hv : v.IsLyndon)
    (hstd : (h2 : 2 ≤ u.length) → v ≤ stdRight u h2) :
    stdRight (u ++ v) (by
      rw [List.length_append]
      have := List.length_pos_of_ne_nil hu.ne_nil
      have := List.length_pos_of_ne_nil hv.ne_nil; omega) = v := by
  have hw2 : 2 ≤ (u ++ v).length := by
    rw [List.length_append]
    have := List.length_pos_of_ne_nil hu.ne_nil
    have := List.length_pos_of_ne_nil hv.ne_nil; omega
  have htail_ne : (u ++ v).tail ≠ [] := by
    rcases u with _ | ⟨a, u'⟩; · exact (hu.ne_nil rfl).elim
    simp only [List.cons_append, List.tail_cons]
    exact List.append_ne_nil_of_right_ne_nil _ hv.ne_nil
  have hv_suf : v <:+ (u ++ v).tail := by
    rcases u with _ | ⟨a, u'⟩; · exact (hu.ne_nil rfl).elim
    exact ⟨u', by simp⟩
  let m := stdRight (u ++ v) hw2
  have hm_def : m = minSuffix (u ++ v).tail htail_ne := rfl
  have hm_lynd : m.IsLyndon := isLyndon_minSuffix _ htail_ne
  obtain ⟨_, hm_suf⟩ := minSuffix_mem (u ++ v).tail htail_ne
  rw [← hm_def] at hm_suf
  have hv_le_len : v.length ≤ m.length :=
    length_le_minSuffix_of_isLyndon_suffix (u ++ v).tail htail_ne hv hv_suf
  rcases eq_or_lt_of_le hv_le_len with heq_len | hlt_len
  · rcases hv_suf with ⟨p₁, hp₁⟩
    rcases hm_suf with ⟨p₂, hp₂⟩
    have hl1 : p₁.length = (u ++ v).tail.length - v.length := by
      have := congrArg List.length hp₁; rw [List.length_append] at this; omega
    have hl2 : p₂.length = (u ++ v).tail.length - v.length := by
      have := congrArg List.length hp₂; rw [List.length_append, ← heq_len] at this; omega
    have hd1 := congrArg (List.drop ((u ++ v).tail.length - v.length)) hp₁
    have hd2 := congrArg (List.drop ((u ++ v).tail.length - v.length)) hp₂
    conv_lhs at hd1 => rw [← hl1, List.drop_left]
    conv_lhs at hd2 => rw [← hl2, List.drop_left]
    exact hd2.trans hd1.symm
  · exfalso
    rcases u with _ | ⟨a, u'⟩; · exact (hu.ne_nil rfl).elim
    simp only [List.cons_append, List.tail_cons] at hm_suf
    rcases hm_suf with ⟨p, hp⟩
    have hlen_hp : p.length + m.length = u'.length + v.length := by
      simpa [List.length_append] using congrArg List.length hp
    have hp_lt : p.length < u'.length := by omega
    let t := u'.drop p.length
    have ht_ne : t ≠ [] := fun h0 ↦ by
      have hl := congrArg List.length h0; simp only [t, List.length_drop, List.length_nil] at hl
      omega
    have ht1 : p = u'.take p.length := by
      have h := congrArg (List.take p.length) hp
      rwa [List.take_left, List.take_append_of_le_length hp_lt.le] at h
    have hu'_eq : u' = p ++ t := by
      conv_lhs => rw [← List.take_append_drop p.length u', ← ht1]
    have hm_eq : m = t ++ v := by
      have hp' := hp; rw [hu'_eq, List.append_assoc] at hp'
      exact List.append_cancel_left hp'
    have hu2 : 2 ≤ (a :: u').length := by
      have := List.length_pos_of_ne_nil ht_ne; simp only [List.length_cons]; omega
    have hu'_ne : u' ≠ [] := fun h0 ↦ by subst h0; simp [t] at ht_ne
    have hstd_le_t : stdRight (a :: u') hu2 ≤ t :=
      minSuffix_le u' hu'_ne ht_ne ⟨p, hu'_eq.symm⟩
    have hv_le_t : v ≤ t := (hstd hu2).trans hstd_le_t
    have hm_lt_v : m < v :=
      (isLyndon_iff_lt_proper_suffix.mp hm_lynd).2 t v ht_ne hv.ne_nil hm_eq
    have ht_le_m : t ≤ m := list_prefix_le ⟨v, hm_eq.symm⟩
    exact not_lt_of_ge (hv_le_t.trans ht_le_m) hm_lt_v

private lemma stdSplit_length_lt {α : Type*} [LinearOrder α] {w : List α}
    (hlynd : w.IsLyndon) (hw : 2 ≤ w.length) :
    (stdLeft w hw).length < w.length ∧ (stdRight w hw).length < w.length := by
  have hspec := stdSplit_spec hlynd hw
  have hl := congrArg List.length hspec.1; rw [List.length_append] at hl
  have h1 := hspec.2.2.2.2.1; have h2 := hspec.2.2.2.2.2
  omega

private def stdBracket {α : Type*} [LinearOrder α] :
    (w : List α) → w.IsLyndon → FreeMagma α
  | [], hw => (hw.ne_nil rfl).elim
  | [a], _ => FreeMagma.of a
  | a :: b :: rest, hw =>
    let w := a :: b :: rest
    have hw2 : 2 ≤ w.length := by simp [w]
    have hspec := stdSplit_spec hw hw2
    have hlt := stdSplit_length_lt hw hw2
    stdBracket (stdLeft w hw2) hspec.2.1 * stdBracket (stdRight w hw2) hspec.2.2.1
termination_by w => w.length
decreasing_by
  · exact hlt.1
  · exact hlt.2

private theorem stdBracket_singleton {α : Type*} [LinearOrder α] (a : α) :
    stdBracket [a] (List.isLyndon_singleton a) = FreeMagma.of a := by
  rw [stdBracket]

private theorem stdBracket_of_two_le {α : Type*} [LinearOrder α] {w : List α}
    (hw : w.IsLyndon) (hw2 : 2 ≤ w.length) :
    stdBracket w hw =
      stdBracket (stdLeft w hw2) (stdSplit_spec hw hw2).2.1 *
        stdBracket (stdRight w hw2) (stdSplit_spec hw hw2).2.2.1 := by
  rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hw2
  · simp at hw2
  · rw [stdBracket]

/-- Canonical $\mathbb{Z}$-Lie algebra homomorphism from `FreeLieAlgebra ℤ (Fin n)` into
`FreeAlgebra ℚ (Fin n)`. -/
noncomputable def freeLieIntToFreeAlg (n : ℕ) :
    FreeLieAlgebra ℤ (Fin n) →ₗ⁅ℤ⁆ FreeAlgebra ℚ (Fin n) :=
  FreeLieAlgebra.lift ℤ (FreeAlgebra.ι ℚ)

@[simp] theorem freeLieIntToFreeAlg_of (n : ℕ) (a : Fin n) :
    freeLieIntToFreeAlg n (FreeLieAlgebra.of ℤ a) = FreeAlgebra.ι ℚ a := by
  rw [freeLieIntToFreeAlg]
  change (FreeLieAlgebra.lift ℤ (L := FreeAlgebra ℚ (Fin n)) (FreeAlgebra.ι ℚ))
    (FreeLieAlgebra.of ℤ a) = FreeAlgebra.ι ℚ a
  exact FreeLieAlgebra.lift_of_apply (R := ℤ) (X := Fin n) (L := FreeAlgebra ℚ (Fin n))
    (FreeAlgebra.ι ℚ) a

private theorem stdBracket_triangular (n : ℕ) :
    ∀ (d : ℕ) (w : List (Fin n)), w.length = d → ∀ (hw : w.IsLyndon),
      let P := freeLieIntToFreeAlg n (TauCeti.FreeLieAlgebra.word ℤ (stdBracket w hw))
      P ∈ freeAlgHomogeneous n d ∧
      freeAlgWordCoeff ℚ n (FreeMonoid.ofList w) P = 1 ∧
      ∀ z : FreeMonoid (Fin n), freeAlgWordCoeff ℚ n z P ≠ 0 →
        z.toList.length = d ∧ w ≤ z.toList := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro w hlen hw
    rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact (hw.ne_nil rfl).elim
    · have hd1 : 1 = d := hlen
      have hP : freeLieIntToFreeAlg n (TauCeti.FreeLieAlgebra.word ℤ (stdBracket [a] hw)) =
          freeAlgWord ℚ (FreeMonoid.of a) := by
        rw [stdBracket_singleton, TauCeti.FreeLieAlgebra.word_of, freeLieIntToFreeAlg_of,
          freeAlgWord_of]
      refine ⟨?_, ?_, fun z hz ↦ ?_⟩
      · rw [hP]; exact word_mem_freeAlgHomogeneous (by simpa [FreeMonoid.toList_of] using hd1)
      · rw [hP, FreeMonoid.ofList_singleton, freeAlgWordCoeff_word]; simp
      · rw [hP, freeAlgWordCoeff_word] at hz
        split_ifs at hz with heq
        · simp [← heq, FreeMonoid.toList_of, hd1]
        · exact (hz rfl).elim
    · let w' := a :: b :: rest
      have hw2 : 2 ≤ w'.length := by simp [w']
      have hspec := stdSplit_spec hw hw2
      let u := stdLeft w' hw2
      let v := stdRight w' hw2
      have hw'_eq : w' = u ++ v := hspec.1
      have hu : u.IsLyndon := hspec.2.1
      have hv : v.IsLyndon := hspec.2.2.1
      have hlen_w' : w'.length = u.length + v.length := by
        have := congrArg List.length hw'_eq; rwa [List.length_append] at this
      have hlen_d : w'.length = d := hlen
      have hlen_sum : u.length + v.length = d := hlen_w'.symm.trans hlen_d
      have hlu : u.length < d := by
        have hv1 : 1 ≤ v.length := hspec.2.2.2.2.2
        omega
      have hlv : v.length < d := by
        have hu1 : 1 ≤ u.length := hspec.2.2.2.2.1
        omega
      obtain ⟨hu_hom, hu_diag, hu_tri⟩ := ih u.length hlu u rfl hu
      obtain ⟨hv_hom, hv_diag, hv_tri⟩ := ih v.length hlv v rfl hv
      let Pu := freeLieIntToFreeAlg n (TauCeti.FreeLieAlgebra.word ℤ (stdBracket u hu))
      let Pv := freeLieIntToFreeAlg n (TauCeti.FreeLieAlgebra.word ℤ (stdBracket v hv))
      have hP_eq : freeLieIntToFreeAlg n (TauCeti.FreeLieAlgebra.word ℤ (stdBracket w' hw)) =
          Pu * Pv - Pv * Pu := by
        rw [stdBracket_of_two_le hw hw2, TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie]
        rfl
      have hhom : Pu * Pv - Pv * Pu ∈ freeAlgHomogeneous n d := by
        rw [← hlen_sum]
        exact sub_mem (mul_mem_freeAlgHomogeneous hu_hom hv_hom)
          (by rw [Nat.add_comm]; exact mul_mem_freeAlgHomogeneous hv_hom hu_hom)
      have hvu_gt : w' < v ++ u :=
        (List.isLyndon_iff_lt_suffix_append.mp hw).2 u v hu.ne_nil hv.ne_nil hw'_eq
      have hPvPu_gt : ∀ z : FreeMonoid (Fin n),
          freeAlgWordCoeff ℚ n z (Pv * Pu) ≠ 0 → w' < z.toList := by
        intro z hz
        rw [freeAlgWordCoeff_mul] at hz
        obtain ⟨k, _, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
        obtain ⟨hl1, hle1⟩ := hv_tri _ (left_ne_zero_of_mul hk_ne)
        obtain ⟨_, hle2⟩ := hu_tri _ (right_ne_zero_of_mul hk_ne)
        rw [FreeMonoid.toList_ofList] at hl1 hle1 hle2
        have hcat := (list_append_le_append hl1.symm hle1 hle2).1
        rw [List.take_append_drop] at hcat
        exact hvu_gt.trans_le hcat
      have hPuPv_tri : ∀ z : FreeMonoid (Fin n),
          freeAlgWordCoeff ℚ n z (Pu * Pv) ≠ 0 → w' ≤ z.toList := by
        intro z hz
        rw [freeAlgWordCoeff_mul] at hz
        obtain ⟨k, _, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
        obtain ⟨hl1, hle1⟩ := hu_tri _ (left_ne_zero_of_mul hk_ne)
        obtain ⟨_, hle2⟩ := hv_tri _ (right_ne_zero_of_mul hk_ne)
        rw [FreeMonoid.toList_ofList] at hl1 hle1 hle2
        have hcat := (list_append_le_append hl1.symm hle1 hle2).1
        rwa [← hw'_eq, List.take_append_drop] at hcat
      refine ⟨by rw [hP_eq]; exact hhom, ?_, fun z hz ↦ ?_⟩
      · rw [hP_eq, map_sub]
        have h2_zero : freeAlgWordCoeff ℚ n (FreeMonoid.ofList w') (Pv * Pu) = 0 := by
          by_contra hne
          have hlt := hPvPu_gt _ hne; rw [FreeMonoid.toList_ofList] at hlt; exact lt_irrefl _ hlt
        rw [h2_zero, sub_zero, freeAlgWordCoeff_mul]
        have hw'_len : (FreeMonoid.ofList w').toList.length = u.length + v.length := by
          rw [FreeMonoid.toList_ofList, hlen_w']
        let k₀ : Fin ((FreeMonoid.ofList w').toList.length + 1) := ⟨u.length, by omega⟩
        rw [Finset.sum_eq_single k₀]
        · have htake : (FreeMonoid.ofList w').toList.take k₀.val = u := by
            change w'.take u.length = u; rw [hw'_eq, List.take_left]
          have hdrop : (FreeMonoid.ofList w').toList.drop k₀.val = v := by
            change w'.drop u.length = v; rw [hw'_eq, List.drop_left]
          rw [htake, hdrop, hu_diag, hv_diag, mul_one]
        · intro k _ hk
          by_contra hmul_ne
          obtain ⟨hl1, _⟩ := hu_tri _ (left_ne_zero_of_mul hmul_ne)
          rw [FreeMonoid.toList_ofList, List.length_take] at hl1
          have hk_le : k.val ≤ (FreeMonoid.ofList w').toList.length := Nat.le_of_lt_succ k.isLt
          have hk_eq : k.val = u.length := by
            change (k.val ⊓ (FreeMonoid.ofList w').toList.length) = u.length at hl1
            rw [Nat.min_eq_left hk_le] at hl1; exact hl1
          exact hk (Fin.ext hk_eq)
        · exact fun h ↦ (h (Finset.mem_univ k₀)).elim
      · rw [hP_eq] at hz
        have hlen_z : z.toList.length = d := by
          by_contra hne_len
          exact hz (freeAlgWordCoeff_eq_zero_of_mem_homogeneous hhom hne_len)
        refine ⟨hlen_z, ?_⟩
        rw [map_sub] at hz
        by_cases h1 : freeAlgWordCoeff ℚ n z (Pu * Pv) ≠ 0
        · exact hPuPv_tri z h1
        · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hz; exact (hPvPu_gt z hz).le

private theorem linearIndependent_rat_lyndonWords (n d : ℕ) :
    LinearIndependent ℚ (fun w : List.lyndonWords (Fin n) d ↦
      freeLieIntToFreeAlg n (TauCeti.FreeLieAlgebra.word ℤ
        (stdBracket w.1 (List.mem_lyndonWords_iff.mp w.2).2))) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc
  by_contra hnot; push Not at hnot
  let supp := s.filter fun w ↦ c w ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨w, hw, hcw⟩ := hnot; exact ⟨w, Finset.mem_filter.mpr ⟨hw, hcw⟩⟩
  let w₀ : List.lyndonWords (Fin n) d := supp.min' hsupp_ne
  have hw₀_mem := Finset.min'_mem supp hsupp_ne
  have hw₀_s : w₀ ∈ s := (Finset.mem_filter.mp hw₀_mem).1
  have hcw₀ : c w₀ ≠ 0 := (Finset.mem_filter.mp hw₀_mem).2
  have heval := congrArg (freeAlgWordCoeff ℚ n (FreeMonoid.ofList w₀.1)) hc
  rw [map_sum, map_zero, Finset.sum_eq_single w₀] at heval
  · have htri := stdBracket_triangular n d w₀.1 (List.mem_lyndonWords_iff.mp w₀.2).1
      (List.mem_lyndonWords_iff.mp w₀.2).2
    rw [map_smul, htri.2.1, smul_eq_mul, mul_one] at heval
    exact hcw₀ heval
  · intro w hw hne; rw [map_smul]
    by_cases hcw : c w = 0
    · rw [hcw, zero_smul]
    · have hw₀_lt_w : w₀.1 < w.1 :=
        lt_of_le_of_ne (Finset.min'_le supp w (Finset.mem_filter.mpr ⟨hw, hcw⟩))
          fun heq ↦ hne (Subtype.ext heq.symm)
      have hc0 : freeAlgWordCoeff ℚ n (FreeMonoid.ofList w₀.1)
          (freeLieIntToFreeAlg n (TauCeti.FreeLieAlgebra.word ℤ
            (stdBracket w.1 (List.mem_lyndonWords_iff.mp w.2).2))) = 0 := by
        by_contra hnz
        have hle := (stdBracket_triangular n d w.1 (List.mem_lyndonWords_iff.mp w.2).1
          (List.mem_lyndonWords_iff.mp w.2).2).2.2 _ hnz
        rw [FreeMonoid.toList_ofList] at hle
        exact not_le_of_gt hw₀_lt_w hle.2
      rw [hc0, smul_zero]
  · exact fun h ↦ (h hw₀_s).elim

private def lyndonLieSetGe (n d : ℕ) (b : List (Fin n)) : Set (FreeLieAlgebra ℤ (Fin n)) :=
  {x | ∃ (w : List (Fin n)) (hw : w.IsLyndon),
    w.length = d ∧ b ≤ w ∧ x = TauCeti.FreeLieAlgebra.word ℤ (stdBracket w hw)}

private def lyndonLieSet (n d : ℕ) : Set (FreeLieAlgebra ℤ (Fin n)) :=
  {x | ∃ (w : List (Fin n)) (hw : w.IsLyndon),
    w.length = d ∧ x = TauCeti.FreeLieAlgebra.word ℤ (stdBracket w hw)}

private lemma lyndonLieSetGe_mono {n d : ℕ} {b₁ b₂ : List (Fin n)} (h : b₁ ≤ b₂) :
    lyndonLieSetGe n d b₂ ⊆ lyndonLieSetGe n d b₁ :=
  fun _ ⟨w, hw, hl, hbw, hx⟩ ↦ ⟨w, hw, hl, h.trans hbw, hx⟩

private lemma lyndonLieSetGe_subset (n d : ℕ) (b : List (Fin n)) :
    lyndonLieSetGe n d b ⊆ lyndonLieSet n d :=
  fun _ ⟨w, hw, hl, _, hx⟩ ↦ ⟨w, hw, hl, hx⟩

private lemma filter_gt_card_lt {α : Type*} [Fintype α] [LinearOrder α] {d : ℕ}
    {a b : List α} (hb_len : b.length = d) (hab : a < b) :
    ((List.wordsOfLength α d).filter fun z ↦ b < z).card <
      ((List.wordsOfLength α d).filter fun z ↦ a < z).card := by
  refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hab.trans hz.2⟩
  · exact lt_irrefl b (Finset.mem_filter.mp
      (hsub (Finset.mem_filter.mpr ⟨List.mem_wordsOfLength.mpr hb_len, hab⟩))).2

private theorem shirshov_witt_int_span (n : ℕ) :
    ∀ d : ℕ,
      (∀ (u v : List (Fin n)) (hu : u.IsLyndon) (hv : v.IsLyndon),
        u < v → u.length + v.length = d →
        ⁅TauCeti.FreeLieAlgebra.word ℤ (stdBracket u hu),
          TauCeti.FreeLieAlgebra.word ℤ (stdBracket v hv)⁆ ∈
          Submodule.span ℤ (lyndonLieSetGe n d (u ++ v))) ∧
      (∀ m : FreeMagma (Fin n), m.length = d →
        TauCeti.FreeLieAlgebra.word ℤ m ∈ Submodule.span ℤ (lyndonLieSet n d)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih_d =>
    have hbracket : ∀ (u v : List (Fin n)) (hu : u.IsLyndon) (hv : v.IsLyndon),
        u < v → u.length + v.length = d →
        ⁅TauCeti.FreeLieAlgebra.word ℤ (stdBracket u hu),
          TauCeti.FreeLieAlgebra.word ℤ (stdBracket v hv)⁆ ∈
          Submodule.span ℤ (lyndonLieSetGe n d (u ++ v)) := by
      let measure (p : List (Fin n) × List (Fin n)) : ℕ ×ₗ ℕ :=
        toLex (((List.wordsOfLength (Fin n) d).filter fun z ↦ p.1 ++ p.2 < z).card, p.1.length)
      suffices hrec : ∀ p : List (Fin n) × List (Fin n),
          ∀ (hu : p.1.IsLyndon) (hv : p.2.IsLyndon),
          p.1 < p.2 → p.1.length + p.2.length = d →
          ⁅TauCeti.FreeLieAlgebra.word ℤ (stdBracket p.1 hu),
            TauCeti.FreeLieAlgebra.word ℤ (stdBracket p.2 hv)⁆ ∈
            Submodule.span ℤ (lyndonLieSetGe n d (p.1 ++ p.2)) from
        fun u v hu hv huv hlen ↦ hrec (u, v) hu hv huv hlen
      intro p
      induction p using (InvImage.wf measure (WellFounded.prod_lex
          Nat.lt_wfRel.wf Nat.lt_wfRel.wf)).induction with
      | h p ih_pair =>
        rcases p with ⟨u, v⟩
        intro hu hv huv hlen
        have hlen_uv : u.length + v.length = d := hlen
        by_cases hstd : ∀ h2 : 2 ≤ u.length, v ≤ stdRight u h2
        · have hw_lynd : (u ++ v).IsLyndon := isLyndon_append hu hv huv
          have hw2 : 2 ≤ (u ++ v).length := by
            rw [List.length_append]
            have := List.length_pos_of_ne_nil hu.ne_nil
            have := List.length_pos_of_ne_nil hv.ne_nil; omega
          have hr_eq : stdRight (u ++ v) hw2 = v := stdRight_append_eq hu hv hstd
          have hl_eq : stdLeft (u ++ v) hw2 = u := by
            change (u ++ v).take ((u ++ v).length - (stdRight (u ++ v) hw2).length) = u
            rw [hr_eq, List.length_append, Nat.add_sub_cancel, List.take_left]
          have hbr_eq : TauCeti.FreeLieAlgebra.word ℤ (stdBracket (u ++ v) hw_lynd) =
              ⁅TauCeti.FreeLieAlgebra.word ℤ (stdBracket u hu),
                TauCeti.FreeLieAlgebra.word ℤ (stdBracket v hv)⁆ := by
            rw [stdBracket_of_two_le hw_lynd hw2, TauCeti.FreeLieAlgebra.word_mul]
            have h1 : stdBracket (stdLeft (u ++ v) hw2) (stdSplit_spec hw_lynd hw2).2.1 =
                stdBracket u hu := by congr 1
            have h2 : stdBracket (stdRight (u ++ v) hw2) (stdSplit_spec hw_lynd hw2).2.2.1 =
                stdBracket v hv := by congr 1
            rw [h1, h2]
          rw [← hbr_eq]
          exact Submodule.subset_span
            ⟨u ++ v, hw_lynd, by rw [List.length_append, hlen_uv], le_rfl, rfl⟩
        · push Not at hstd
          obtain ⟨hu2, hu2_lt_v⟩ := hstd
          have hspec := stdSplit_spec hu hu2
          let u₁ := stdLeft u hu2
          let u₂ := stdRight u hu2
          have hu_eq : u = u₁ ++ u₂ := hspec.1
          have hu₁ : u₁.IsLyndon := hspec.2.1
          have hu₂ : u₂.IsLyndon := hspec.2.2.1
          have hu₁_lt_u₂ : u₁ < u₂ := hspec.2.2.2.1
          have hu₁_pos : 1 ≤ u₁.length := hspec.2.2.2.2.1
          have hu₂_pos : 1 ≤ u₂.length := hspec.2.2.2.2.2
          have hu_len : u.length = u₁.length + u₂.length := by rw [hu_eq, List.length_append]
          let U₁ := TauCeti.FreeLieAlgebra.word ℤ (stdBracket u₁ hu₁)
          let U₂ := TauCeti.FreeLieAlgebra.word ℤ (stdBracket u₂ hu₂)
          let V := TauCeti.FreeLieAlgebra.word ℤ (stdBracket v hv)
          have hU_eq : TauCeti.FreeLieAlgebra.word ℤ (stdBracket u hu) = ⁅U₁, U₂⁆ := by
            rw [stdBracket_of_two_le hu hu2, TauCeti.FreeLieAlgebra.word_mul]
          have hjac : ⁅⁅U₁, U₂⁆, V⁆ = ⁅U₁, ⁅U₂, V⁆⁆ - ⁅U₂, ⁅U₁, V⁆⁆ := by
            have hl := leibniz_lie U₁ U₂ V
            have hsum : ⁅⁅U₁, U₂⁆, V⁆ + ⁅U₂, ⁅U₁, V⁆⁆ = ⁅U₁, ⁅U₂, V⁆⁆ := hl.symm
            exact eq_sub_of_add_eq hsum
          rw [hU_eq, hjac]
          refine sub_mem ?_ ?_
          · have hd₂ : u₂.length + v.length < d := by
              calc u₂.length + v.length
                  < u₁.length + u₂.length + v.length := by omega
                _ = u.length + v.length := by rw [← hu_len]
                _ = d := hlen_uv
            have hU₂V := (ih_d (u₂.length + v.length) hd₂).1 u₂ v hu₂ hv hu2_lt_v rfl
            change (LieAlgebra.ad ℤ (FreeLieAlgebra ℤ (Fin n)) U₁) ⁅U₂, V⁆ ∈ _
            rw [← Submodule.mem_comap]
            refine (Submodule.span_le.mpr ?_) hU₂V
            rintro _ ⟨w, hw_lynd, hw_len, hw_ge, rfl⟩
            change ⁅U₁, TauCeti.FreeLieAlgebra.word ℤ (stdBracket w hw_lynd)⁆ ∈
              Submodule.span ℤ (lyndonLieSetGe n d (u ++ v))
            have hu₂_lt_u₂v : u₂ < u₂ ++ v := not_le.mp fun hle ↦ by
              have heq := le_antisymm hle (list_prefix_le ⟨v, rfl⟩)
              have hll := congrArg List.length heq
              rw [List.length_append, Nat.add_eq_left, List.length_eq_zero_iff] at hll
              exact hv.ne_nil hll
            have hu₁_lt_w : u₁ < w := (hu₁_lt_u₂.trans hu₂_lt_u₂v).trans_le hw_ge
            have hsum_w : u₁.length + w.length = d := by
              calc u₁.length + w.length
                  = u₁.length + (u₂.length + v.length) := by rw [hw_len]
                _ = (u₁.length + u₂.length) + v.length := (Nat.add_assoc _ _ _).symm
                _ = u.length + v.length := by rw [← hu_len]
                _ = d := hlen_uv
            have huv_le_u₁w : u ++ v ≤ u₁ ++ w := by
              rw [hu_eq, List.append_assoc]
              exact (list_append_le_append rfl le_rfl hw_ge).1
            have hmeas : Prod.Lex (· < ·) (· < ·) (ofLex (measure (u₁, w)))
                (ofLex (measure (u, v))) := by
              rcases eq_or_lt_of_le huv_le_u₁w with heq_cat | hlt_cat
              · have hfirst : ((List.wordsOfLength (Fin n) d).filter fun z ↦ u₁ ++ w < z).card =
                    ((List.wordsOfLength (Fin n) d).filter fun z ↦ u ++ v < z).card := by
                  rw [← heq_cat]
                change Prod.Lex (· < ·) (· < ·)
                  (((List.wordsOfLength (Fin n) d).filter fun z ↦ u₁ ++ w < z).card, u₁.length)
                  (((List.wordsOfLength (Fin n) d).filter fun z ↦ u ++ v < z).card, u.length)
                rw [hfirst]
                exact Prod.Lex.right _ (by
                  calc u₁.length < u₁.length + u₂.length := Nat.lt_add_of_pos_right hu₂_pos
                    _ = u.length := hu_len.symm)
              · exact Prod.Lex.left _ _
                  (filter_gt_card_lt (by rw [List.length_append, hsum_w]) hlt_cat)
            exact Submodule.span_mono (lyndonLieSetGe_mono huv_le_u₁w)
              (ih_pair (u₁, w) hmeas hu₁ hw_lynd hu₁_lt_w hsum_w)
          · have hd₁ : u₁.length + v.length < d := by omega
            have hu₁_lt_v : u₁ < v := (list_prefix_le ⟨u₂, hu_eq.symm⟩).trans_lt huv
            have hU₁V := (ih_d (u₁.length + v.length) hd₁).1 u₁ v hu₁ hv hu₁_lt_v rfl
            change (LieAlgebra.ad ℤ (FreeLieAlgebra ℤ (Fin n)) U₂) ⁅U₁, V⁆ ∈ _
            rw [← Submodule.mem_comap]
            refine (Submodule.span_le.mpr ?_) hU₁V
            rintro _ ⟨w', hw'_lynd, hw'_len, hw'_ge, rfl⟩
            change ⁅U₂, TauCeti.FreeLieAlgebra.word ℤ (stdBracket w' hw'_lynd)⁆ ∈
              Submodule.span ℤ (lyndonLieSetGe n d (u ++ v))
            rcases lt_trichotomy u₂ w' with hlt_u2 | heq_u2 | hgt_u2
            · have hrot_u : u₁ ++ u₂ < u₂ ++ u₁ := by
                rw [← hu_eq]
                exact (List.isLyndon_iff_lt_suffix_append.mp hu).2 u₁ u₂ hu₁.ne_nil hu₂.ne_nil hu_eq
              have hlt1 := list_append_lt_append_right_of_length_eq
                (by simp [List.length_append, Nat.add_comm]) v hrot_u
              have hle2 := (list_append_le_append (u₁ := u₂) (u₂ := u₂) rfl le_rfl hw'_ge).1
              have hlt_cat : u ++ v < u₂ ++ w' := by
                rw [hu_eq]; exact hlt1.trans_le (by simpa [List.append_assoc] using hle2)
              have hsum_w' : u₂.length + w'.length = d := by
                have h1 : w'.length = u₁.length + v.length := hw'_len
                omega
              have hmeas : Prod.Lex (· < ·) (· < ·) (ofLex (measure (u₂, w')))
                  (ofLex (measure (u, v))) :=
                Prod.Lex.left _ _ (filter_gt_card_lt (by rw [List.length_append, hsum_w']) hlt_cat)
              exact Submodule.span_mono (lyndonLieSetGe_mono hlt_cat.le)
                (ih_pair (u₂, w') hmeas hu₂ hw'_lynd hlt_u2 hsum_w')
            · have hsame : U₂ = TauCeti.FreeLieAlgebra.word ℤ (stdBracket w' hw'_lynd) := by
                subst heq_u2; rfl
              rw [← hsame, lie_self]; exact zero_mem _
            · rw [← lie_skew]; refine neg_mem ?_
              have hu₂v_lt_vu₂ : u₂ ++ v < v ++ u₂ :=
                (List.isLyndon_iff_lt_suffix_append.mp
                  (isLyndon_append hu₂ hv hu2_lt_v)).2 u₂ v hu₂.ne_nil hv.ne_nil rfl
              have hlt1 := list_append_lt_append_left u₁ hu₂v_lt_vu₂
              have hle2 := (list_append_le_append (v₁ := u₂) (v₂ := u₂)
                (by rw [List.length_append, hw'_len]) hw'_ge le_rfl).1
              have hlt_cat : u ++ v < w' ++ u₂ := by
                rw [hu_eq, List.append_assoc]
                exact hlt1.trans_le (by simpa [List.append_assoc] using hle2)
              have hsum_w' : w'.length + u₂.length = d := by
                have h1 : w'.length = u₁.length + v.length := hw'_len
                omega
              have hmeas : Prod.Lex (· < ·) (· < ·) (ofLex (measure (w', u₂)))
                  (ofLex (measure (u, v))) :=
                Prod.Lex.left _ _ (filter_gt_card_lt (by rw [List.length_append, hsum_w']) hlt_cat)
              exact Submodule.span_mono (lyndonLieSetGe_mono hlt_cat.le)
                (ih_pair (w', u₂) hmeas hw'_lynd hu₂ hgt_u2 hsum_w')
    refine ⟨hbracket, fun m hm_len ↦ ?_⟩
    cases m with
    | of a =>
      subst hm_len
      exact Submodule.subset_span
        ⟨[a], List.isLyndon_singleton a, rfl, by rw [stdBracket_singleton]⟩
    | mul m₁ m₂ =>
      have hm₁_pos : 1 ≤ m₁.length := m₁.length_pos
      have hm₂_pos : 1 ≤ m₂.length := m₂.length_pos
      have hm₁_span := (ih_d m₁.length (by rw [← hm_len]; exact Nat.lt_add_of_pos_right hm₂_pos)).2
        m₁ rfl
      have hm₂_span := (ih_d m₂.length (by rw [← hm_len]; exact Nat.lt_add_of_pos_left hm₁_pos)).2
        m₂ rfl
      change TauCeti.FreeLieAlgebra.word ℤ (m₁ * m₂) ∈ _
      rw [TauCeti.FreeLieAlgebra.word_mul]
      refine LinearMap.BilinMap.apply_apply_mem_of_mem_span
        (Submodule.span ℤ (lyndonLieSet n d)) _ _
        (LieAlgebra.ad ℤ (FreeLieAlgebra ℤ (Fin n))).toLinearMap ?_
        (TauCeti.FreeLieAlgebra.word ℤ m₁) (TauCeti.FreeLieAlgebra.word ℤ m₂) hm₁_span hm₂_span
      rintro _ ⟨u, hu_lynd, hu_len, rfl⟩ _ ⟨v, hv_lynd, hv_len, rfl⟩
      change ⁅TauCeti.FreeLieAlgebra.word ℤ (stdBracket u hu_lynd),
        TauCeti.FreeLieAlgebra.word ℤ (stdBracket v hv_lynd)⁆ ∈
          Submodule.span ℤ (lyndonLieSet n d)
      rcases lt_trichotomy u v with huv | rfl | hvu
      · exact Submodule.span_mono (lyndonLieSetGe_subset n d (u ++ v))
          (hbracket u v hu_lynd hv_lynd huv (by rw [hu_len, hv_len]; exact hm_len))
      · have hsame : stdBracket u hu_lynd = stdBracket u hv_lynd := rfl
        rw [hsame, lie_self]; exact zero_mem _
      · rw [← lie_skew]
        exact neg_mem (Submodule.span_mono (lyndonLieSetGe_subset n d (v ++ u))
          (hbracket v u hv_lynd hu_lynd hvu
            (by rw [hu_len, hv_len, Nat.add_comm]; exact hm_len)))

/-- Injectivity of $\mathrm{Lie}_{\mathbb{Z}}(n) \to \boldsymbol{A}$ on every homogeneous degree
$d \in \mathbb{N}$ via the Chen–Fox–Lyndon / Shirshov–Witt basis. -/
theorem freeLieIntToFreeAlg_eq_zero_of_homogeneous {n d : ℕ}
    {x : FreeLieAlgebra ℤ (Fin n)}
    (hx : x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ (Fin n) d)
    (h0 : freeLieIntToFreeAlg n x = 0) : x = 0 := by
  classical
  have hx_span : x ∈ Submodule.span ℤ (lyndonLieSet n d) := by
    rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_def] at hx
    refine (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨m, rfl, rfl⟩
    exact (shirshov_witt_int_span n m.length).2 m rfl
  let fam : List.lyndonWords (Fin n) d → FreeLieAlgebra ℤ (Fin n) :=
    fun w ↦ TauCeti.FreeLieAlgebra.word ℤ (stdBracket w.1 (List.mem_lyndonWords_iff.mp w.2).2)
  have hset_eq : lyndonLieSet n d = Set.range fam := by
    ext y; simp only [lyndonLieSet, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists,
      List.mem_lyndonWords_iff, fam]
    exact ⟨fun ⟨w, hw, hl, h⟩ ↦ ⟨w, ⟨hl, hw⟩, h.symm⟩, fun ⟨w, ⟨hl, hw⟩, h⟩ ↦ ⟨w, hw, hl, h.symm⟩⟩
  rw [hset_eq, Submodule.mem_span_range_iff_exists_fun] at hx_span
  obtain ⟨c, rfl⟩ := hx_span
  have hmap : ∑ w : List.lyndonWords (Fin n) d,
      (c w : ℚ) • freeLieIntToFreeAlg n (fam w) = 0 := by
    have h1 : freeLieIntToFreeAlg n (∑ w, c w • fam w) =
        ∑ w, (c w : ℚ) • freeLieIntToFreeAlg n (fam w) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun w _ ↦ by rw [map_zsmul, Int.cast_smul_eq_zsmul]
    rwa [← h1]
  have hc0 := Fintype.linearIndependent_iff.mp (linearIndependent_rat_lyndonWords n d)
    (fun w ↦ (c w : ℚ)) hmap
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [Int.cast_eq_zero.mp (hc0 w), zero_smul]

end LyndonShirshovWitt

end Papers.arxiv_2406_02526
