module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, "Codes with restricted
   overlaps: expandability, constructions, and bounds", arXiv:2411.02899 (v1),
   https://arxiv.org/abs/2411.02899, DOI: https://doi.org/10.1007/s12190-025-02441-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2411_02899.Preliminaries

/-!
# Construction and Cardinality of `(1, k)`-Overlap-Free Codes

This module formalizes the general `(1, k)`-overlap-free block code construction (Construction 2)
and its exact cardinality formula (Corollary 1) for `k ≥ n / 2` from Section 4 of Lidija Stanovnik,
*"Codes with restricted overlaps: expandability, constructions, and bounds"* (`arXiv:2411.02899v1`),
under standard Lean axioms. The maximality characterizations of Construction 2 (Propositions 6,
7, and 8) are formalized in `Papers.arxiv-2411.02899.OneKMaximality`.

## Main declarations

- `NoMergeDecomp`, `decompStep_eq_self_iff_noMergeDecomp`,
  `terminalDecomp_of_isValidDecomp_of_noMergeDecomp`: canonical fixed-point characterization of
  terminal Fimmel--Stanovnik decompositions.
- `LRFamily.exists_false_decomp_of_isProperPrefix`,
  `LRFamily.exists_true_decomp_of_isProperSuffix`: structural prefix/suffix block-factorization
  lemmas for `F : LRFamily α k`.
- `oneKBlockList`, `oneKTerm`, `oneKCode`, `isOverlapFreeCode_oneKCode`, `card_oneKCode`:
  Construction 2 and Corollary 1 for `(1, k)`-overlap-free codes.
- `mem_oneKCode_of_split_blocks`, `mem_oneKCode_of_terminalDecomp_head_false_getLast_true`,
  `mem_oneKCode_of_no_R_prefix_of_no_L_suffix`: membership criteria for `oneKCode n k F`.

## Source correspondence

- Section 4, Construction 2 (lines 198--209) & Corollary 1 (lines 213--257): `oneKCode`,
  `isOverlapFreeCode_oneKCode`, `card_oneKCode`.
-/

public section

namespace Papers.arxiv_2411_02899

/-! ### 1. Structural lemmas on `LRFamily` prefixes/suffixes and `terminalDecomp` -/

section StructuralDecomp
variable {α : Type*}

private lemma length_le_flatten_of_mem {d : List (Bool × List α)} {p : Bool × List α}
    (hp : p ∈ d) : p.2.length ≤ ((d.map Prod.snd).flatten).length := by
  induction d with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons q rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hp with rfl | hmem; · omega
    have := ih hmem; omega

lemma head_snd_prefix_flatten {d : List (Bool × List α)} (hd : d ≠ []) :
    (d.head hd).2 <+: (d.map Prod.snd).flatten := by
  rcases d with _ | ⟨p, rest⟩; · exact False.elim (hd rfl)
  exact List.prefix_append p.2 _

lemma getLast_snd_suffix_flatten {d : List (Bool × List α)} (hd : d ≠ []) :
    (d.getLast hd).2 <:+ (d.map Prod.snd).flatten := by
  induction d with
  | nil => exact False.elim (hd rfl)
  | cons p rest ih =>
    rcases rest with _ | ⟨q, rest'⟩; · simp
    exact (ih (List.cons_ne_nil q rest')).trans (List.suffix_append p.2 _)

private lemma sum_map_length_eq_length_flatten (d : List (Bool × List α)) :
    (d.map (fun p ↦ p.2.length)).sum = ((d.map Prod.snd).flatten).length := by
  induction d <;> simp [*]

lemma prefix_of_prefix_append_le {u v p : List α} (hpre : p <+: u ++ v)
    (hle : p.length ≤ u.length) : p <+: u := by
  rcases hpre with ⟨t, ht⟩
  have h1 : (u ++ v).take p.length = p := by rw [← ht, List.take_left]
  rw [List.take_append_of_le_length hle] at h1; rw [← h1]; exact List.take_prefix _ _

lemma drop_prefix_of_prefix_append_gt {u v p : List α} (hpre : p <+: u ++ v)
    (hgt : u.length < p.length) : u ++ p.drop u.length = p ∧ p.drop u.length <+: v := by
  have htake : p.take u.length = u := by
    rcases hpre with ⟨t, ht⟩; have h1 : (u ++ v).take u.length = u := List.take_left
    rw [← ht, List.take_append_of_le_length (by omega)] at h1; exact h1
  have hp_eq : u ++ p.drop u.length = p := by
    simpa only [htake] using List.take_append_drop u.length p
  rcases hpre with ⟨t, ht⟩
  exact ⟨hp_eq, t, List.append_cancel_left (by rw [← List.append_assoc, hp_eq, ht])⟩

lemma suffix_of_suffix_append_le {u v s : List α} (hsuf : s <:+ u ++ v)
    (hle : s.length ≤ v.length) : s <:+ v := by
  rcases hsuf with ⟨t, ht⟩
  have hdrop : (u ++ v).drop ((u ++ v).length - s.length) = s := by
    rw [← ht, List.length_append, Nat.add_sub_cancel_right, List.drop_left]
  rw [show (u ++ v).length - s.length = u.length + (v.length - s.length) by
    rw [List.length_append]; omega, ← List.drop_drop, List.drop_left] at hdrop
  rw [← hdrop]; exact List.drop_suffix _ _

lemma take_suffix_of_suffix_append_gt {u v s : List α} (hsuf : s <:+ u ++ v)
    (hgt : v.length < s.length) :
    s.take (s.length - v.length) ++ v = s ∧ s.take (s.length - v.length) <:+ u := by
  have hdrop : s.drop (s.length - v.length) = v := by
    rcases hsuf with ⟨t, ht⟩
    have h1 : (t ++ s).drop (t.length + (s.length - v.length)) =
        s.drop (s.length - v.length) := by rw [← List.drop_drop, List.drop_left]
    have hlen_ht := congrArg List.length ht
    simp only [List.length_append] at hlen_ht
    rw [← h1, show t.length + (s.length - v.length) = u.length by omega, ht, List.drop_left]
  have hs_eq : s.take (s.length - v.length) ++ v = s := by
    simpa only [hdrop] using List.take_append_drop (s.length - v.length) s
  rcases hsuf with ⟨t, ht⟩
  exact ⟨hs_eq, t, List.append_cancel_right (by rw [List.append_assoc, hs_eq, ht])⟩

/-- A tagged decomposition `d` has no mergeable adjacent `(false, u), (true, v)` pair at threshold
`k` if every adjacent pair `(false, u), (true, v)` in `d` satisfies `k < u.length + v.length`. -/
def NoMergeDecomp (k : ℕ) : List (Bool × List α) → Prop
  | [] => True
  | [_] => True
  | (false, u) :: (true, v) :: rest =>
    k < u.length + v.length ∧ NoMergeDecomp k ((true, v) :: rest)
  | _ :: y :: rest => NoMergeDecomp k (y :: rest)

@[simp] lemma noMergeDecomp_nil (k : ℕ) : NoMergeDecomp k ([] : List (Bool × List α)) := trivial
@[simp] lemma noMergeDecomp_singleton (k : ℕ) (x : Bool × List α) : NoMergeDecomp k [x] := trivial
@[simp] lemma noMergeDecomp_true_cons (k : ℕ) (u : List α) (rest : List (Bool × List α)) :
    NoMergeDecomp k ((true, u) :: rest) ↔ NoMergeDecomp k rest := by
  rcases rest with _ | ⟨⟨b, v⟩, rest⟩; · simp
  cases b <;> rfl
@[simp] lemma noMergeDecomp_false_false_cons (k : ℕ) (u v : List α)
    (rest : List (Bool × List α)) :
    NoMergeDecomp k ((false, u) :: (false, v) :: rest) ↔
      NoMergeDecomp k ((false, v) :: rest) := by exact Iff.rfl
lemma noMergeDecomp_false_true_cons (k : ℕ) (u v : List α) (rest : List (Bool × List α)) :
    NoMergeDecomp k ((false, u) :: (true, v) :: rest) ↔
      k < u.length + v.length ∧ NoMergeDecomp k ((true, v) :: rest) := by exact Iff.rfl

private lemma noMergeDecomp_cons_cons_of_ne (k : ℕ) (x y : Bool × List α)
    (rest : List (Bool × List α)) (hne : ∀ u v, x = (false, u) → y = (true, v) → False) :
    NoMergeDecomp k (x :: y :: rest) ↔ NoMergeDecomp k (y :: rest) := by
  rcases x with ⟨bx, ux⟩; rcases y with ⟨by_, uy⟩
  cases bx <;> cases by_ <;> first | rfl | exact False.elim (hne ux uy rfl rfl)

/-- Every decomposition whose tags are all `false` has no mergeable pairs. -/
lemma noMergeDecomp_of_forall_false (k : ℕ) {d : List (Bool × List α)}
    (hd : ∀ p ∈ d, p.1 = false) : NoMergeDecomp k d := by
  induction d with
  | nil => trivial
  | cons x rest ih =>
    rcases rest with _ | ⟨y, rest'⟩; · trivial
    have hx := hd x List.mem_cons_self; have hy := hd y (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases x with ⟨bx, ux⟩; rcases y with ⟨by_, uy⟩; dsimp only at hx hy; subst hx hy
    exact ih (fun p hp ↦ hd p (List.mem_cons_of_mem _ hp))

/-- Every decomposition whose tags are all `true` has no mergeable pairs. -/
lemma noMergeDecomp_of_forall_true (k : ℕ) {d : List (Bool × List α)}
    (hd : ∀ p ∈ d, p.1 = true) : NoMergeDecomp k d := by
  induction d with
  | nil => trivial
  | cons x rest ih =>
    have hx := hd x List.mem_cons_self; rcases x with ⟨bx, ux⟩; dsimp only at hx; subst hx
    rw [noMergeDecomp_true_cons]; exact ih (fun p hp ↦ hd p (List.mem_cons_of_mem _ hp))

/-- Prepending a list of `false`-tagged blocks to `d₂` preserves `NoMergeDecomp` provided `d₂` does
not start with a `true`-tagged block. -/
lemma noMergeDecomp_false_append_of_head_false (k : ℕ) {d₁ d₂ : List (Bool × List α)}
    (hd₁ : ∀ p ∈ d₁, p.1 = false) (hd₂ : NoMergeDecomp k d₂)
    (hhead : ∀ h : d₂ ≠ [], (d₂.head h).1 = false) : NoMergeDecomp k (d₁ ++ d₂) := by
  induction d₁ with
  | nil => exact hd₂
  | cons x rest ih =>
    have hx := hd₁ x List.mem_cons_self; rcases x with ⟨bx, ux⟩; dsimp only at hx; subst hx
    have hrest := ih (fun p hp ↦ hd₁ p (List.mem_cons_of_mem _ hp))
    rcases rest with _ | ⟨y, rest'⟩
    · rcases d₂ with _ | ⟨⟨bz, uz⟩, d₂'⟩; · trivial
      have hz : bz = false := hhead (List.cons_ne_nil _ d₂'); subst hz; exact hrest
    · have hy := hd₁ y (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases y with ⟨by_, uy⟩; dsimp only at hy; subst hy; exact hrest

private lemma le_length_flatten_of_noMergeDecomp_of_exists_false_of_getLast_true {k : ℕ}
    {d : List (Bool × List α)} (hnm : NoMergeDecomp k d) (hd : d ≠ [])
    (hlast : (d.getLast hd).1 = true) (hex : ∃ p ∈ d, p.1 = false) :
    k + 1 ≤ ((d.map Prod.snd).flatten).length := by
  induction d with
  | nil => exact False.elim (hd rfl)
  | cons x rest ih =>
    rcases rest with _ | ⟨y, rest'⟩
    · rcases hex with ⟨p, hp, hpf⟩; rcases List.mem_singleton.mp hp with rfl
      dsimp only [List.getLast_singleton] at hlast
      rw [hpf] at hlast; exact False.elim (Bool.false_ne_true hlast)
    · rcases x with ⟨bx, ux⟩; rcases y with ⟨by_, uy⟩
      cases bx
      · cases by_
        · have hih := ih hnm (List.cons_ne_nil _ _) hlast ⟨(false, uy), List.mem_cons_self, rfl⟩
          simp only [List.map_cons, List.flatten_cons, List.length_append] at hih ⊢; omega
        · have hgt := ((noMergeDecomp_false_true_cons k ux uy rest').mp hnm).1
          simp only [List.map_cons, List.flatten_cons, List.length_append]; omega
      · rw [noMergeDecomp_true_cons] at hnm
        rcases hex with ⟨p, hp, hpf⟩; rcases List.mem_cons.mp hp with rfl | hp'
        · exact False.elim (Bool.noConfusion hpf)
        · have hih := ih hnm (List.cons_ne_nil _ _) hlast ⟨p, hp', hpf⟩
          simp only [List.map_cons, List.flatten_cons, List.length_append] at hih ⊢; omega

private lemma exists_false_true_split_of_head_false_getLast_true {k : ℕ}
    {d : List (Bool × List α)} (hnm : NoMergeDecomp k d) (hd : d ≠ [])
    (hhead : (d.head hd).1 = false) (hlast : (d.getLast hd).1 = true) :
    ∃ (d_L d_R : List (Bool × List α)) (u_j v_r : List α),
      (∀ p ∈ d_L, p.1 = false) ∧ k < u_j.length + v_r.length ∧
      NoMergeDecomp k d_R ∧ d = d_L ++ [(false, u_j), (true, v_r)] ++ d_R := by
  induction d with
  | nil => exact False.elim (hd rfl)
  | cons x rest ih =>
    rcases rest with _ | ⟨y, rest'⟩
    · dsimp only [List.head_cons, List.getLast_singleton] at hhead hlast
      rw [hhead] at hlast; exact False.elim (Bool.false_ne_true hlast)
    · rcases x with ⟨bx, ux⟩; rcases y with ⟨by_, uy⟩
      dsimp only [List.head_cons] at hhead; subst hhead
      cases by_
      · obtain ⟨d_L, d_R, u_j, v_r, hfalse_L, hgt, hnm_R, hEq⟩ :=
          ih hnm (List.cons_ne_nil _ _) rfl hlast
        exact ⟨(false, ux) :: d_L, d_R, u_j, v_r,
          fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ rfl) (hfalse_L p),
          hgt, hnm_R, by simp [hEq]⟩
      · rw [noMergeDecomp_false_true_cons, noMergeDecomp_true_cons] at hnm
        exact ⟨[], rest', ux, uy, fun _ h ↦ False.elim (List.not_mem_nil h), hnm.1, hnm.2, rfl⟩

variable [Fintype α] [DecidableEq α] {k : ℕ}

/-- A decomposition `d` is a fixed point of `decompStep F` if and only if `NoMergeDecomp k d`
holds. -/
lemma decompStep_eq_self_iff_noMergeDecomp (F : LRFamily α k) (d : List (Bool × List α)) :
    decompStep F d = d ↔ NoMergeDecomp k d := by
  induction d using decompStep.induct (k := k) with
  | case1 => simp
  | case2 x => simp
  | case3 u v rest hle _ =>
    rw [noMergeDecomp_false_true_cons]
    refine ⟨fun h ↦ ?_, fun ⟨hgt, _⟩ ↦ by omega⟩
    simp only [decompStep_false_true_cons, hle, ↓reduceIte] at h
    have hlen := congrArg List.length h; simp only [List.length_cons] at hlen
    have := length_decompStep_le F rest; omega
  | case4 u v rest hgt ih =>
    simp only [decompStep_false_true_cons, hgt, ↓reduceIte, List.cons.injEq, true_and,
      noMergeDecomp_false_true_cons, ih]
    exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
  | case5 x y rest hne ih =>
    have hstep : decompStep F (x :: y :: rest) = x :: decompStep F (y :: rest) := by
      rcases x with ⟨bx, ux⟩; rcases y with ⟨by_, uy⟩
      cases bx <;> cases by_ <;> first | rfl | exact False.elim (hne ux uy rfl rfl)
    rw [hstep, noMergeDecomp_cons_cons_of_ne k x y rest hne, ← ih]; simp

/-- `decompStep F` distributes over `d₁ ++ d₂` whenever the boundary pair `(d₁.getLast, d₂.head)`
is not a mergeable `(false, u), (true, v)` pair with `u.length + v.length ≤ k`. -/
lemma decompStep_append_of_no_boundary_merge (F : LRFamily α k) (d₁ d₂ : List (Bool × List α))
    (hbnd : ∀ (h₁ : d₁ ≠ []) (h₂ : d₂ ≠ []),
      (d₁.getLast h₁).1 = false → (d₂.head h₂).1 = true →
      k < (d₁.getLast h₁).2.length + (d₂.head h₂).2.length) :
    decompStep F (d₁ ++ d₂) = decompStep F d₁ ++ decompStep F d₂ := by
  induction d₁ using decompStep.induct (k := k) with
  | case1 => rfl
  | case2 x =>
    rcases d₂ with _ | ⟨y, rest₂⟩; · rfl
    simp only [List.singleton_append, decompStep_singleton]
    rcases x with ⟨bx, ux⟩; rcases y with ⟨by_, uy⟩
    cases bx
    · cases by_
      · rfl
      · have hgt : k < ux.length + uy.length :=
          hbnd (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl rfl
        have hnotle : ¬ (ux.length + uy.length ≤ k) := by omega
        simp [decompStep_false_true_cons, hnotle]
    · simp
  | case3 u v rest hle ih =>
    simp only [List.cons_append, decompStep_false_true_cons, hle, ↓reduceIte]
    rcases rest with _ | ⟨z, rest'⟩; · rfl
    rw [ih]; intro h₁ h₂ hf ht; exact hbnd (List.cons_ne_nil _ _) h₂ hf ht
  | case4 u v rest hgt ih =>
    simp only [List.cons_append, decompStep_false_true_cons, hgt, ↓reduceIte]
    simpa only [List.cons_append] using
      congrArg ((false, u) :: ·) (ih (fun h₁ h₂ hf ht ↦ hbnd (List.cons_ne_nil _ _) h₂ hf ht))
  | case5 x y rest hne ih =>
    have hstep (r : List (Bool × List α)) :
        decompStep F (x :: y :: r) = x :: decompStep F (y :: r) := by
      rcases x with ⟨bx, ux⟩; rcases y with ⟨by_, uy⟩
      cases bx <;> cases by_ <;> first | rfl | exact False.elim (hne ux uy rfl rfl)
    have ih' := ih (fun h₁ h₂ hf ht ↦ hbnd (List.cons_ne_nil _ _) h₂ hf ht)
    simp only [List.cons_append] at ih' ⊢
    rw [hstep (rest ++ d₂), hstep rest, List.cons_append, ih']

/-- If `d` is a valid decomposition of a block `u ∈ F.L i ∪ F.R i` (`1 ≤ i ≤ k`), then `d` is
nonempty. -/
lemma ne_nil_of_flatten_mem_union {F : LRFamily α k} {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ k)
    {u : List α} (hu : u ∈ F.L i ∪ F.R i) {d : List (Bool × List α)}
    (hflat : (d.map Prod.snd).flatten = u) : d ≠ [] := by
  rintro rfl; have hlen := F.length_of_mem_union hi₁ hi₂ hu
  rw [← hflat] at hlen; simp at hlen; omega

/-- If a valid decomposition `d` of `u ∈ F.L i ∪ F.R i` (`1 ≤ i ≤ k`) starts with a `true`-tagged
block, then `d = [(true, u)]` and `u ∈ F.R i`. -/
lemma eq_singleton_true_of_head_true {F : LRFamily α k} {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ k)
    {u : List α} (hu : u ∈ F.L i ∪ F.R i) {d : List (Bool × List α)}
    (hval : IsValidDecomp F d) (hflat : (d.map Prod.snd).flatten = u)
    (hd : d ≠ []) (hhead : (d.head hd).1 = true) : d = [(true, u)] ∧ u ∈ F.R i := by
  rcases d with _ | ⟨⟨b₁, u₁⟩, rest⟩; · exact False.elim (hd rfl)
  dsimp only [List.head_cons] at hhead; subst hhead
  rcases hval (true, u₁) List.mem_cons_self with ⟨m, hm, hmem⟩
  rw [Finset.mem_Icc] at hm; simp only [↓reduceIte] at hmem
  rcases rest with _ | ⟨p₂, rest'⟩
  · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hflat; subst hflat
    have him := (F.length_of_mem_union hi₁ hi₂ hu).symm.trans (F.length_of_mem_R hm.1 hm.2 hmem)
    subst him; exact ⟨rfl, hmem⟩
  · exfalso
    have hp₂_pos := (hval.length_pos (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have hu₁_lt : u₁.length < u.length := by
      rw [← hflat]; simp only [List.map_cons, List.flatten_cons, List.length_append]; omega
    have hu₁_pre : u₁ <+: u := by
      rw [← hflat]; simp only [List.map_cons, List.flatten_cons]; exact List.prefix_append u₁ _
    have hu_ext : u ∈ F.lrExtendedSet :=
      (Finset.mem_union.mp hu).elim (F.mem_lrExtendedSet_of_mem_L hi₁ hi₂)
        (F.mem_lrExtendedSet_of_mem_R hi₁ hi₂)
    exact F.not_mem_R_isProperPrefix_lrExtendedSet hm.1 hm.2 hmem hu_ext hu₁_pre
      (fun h ↦ lt_irrefl _ (h ▸ hu₁_lt))

/-- If a valid decomposition `d` of `u ∈ F.L i ∪ F.R i` (`1 ≤ i ≤ k`) ends with a `false`-tagged
block, then `d = [(false, u)]` and `u ∈ F.L i`. -/
lemma eq_singleton_false_of_getLast_false {F : LRFamily α k} {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ k)
    {u : List α} (hu : u ∈ F.L i ∪ F.R i) {d : List (Bool × List α)}
    (hval : IsValidDecomp F d) (hflat : (d.map Prod.snd).flatten = u)
    (hd : d ≠ []) (hlast : (d.getLast hd).1 = false) : d = [(false, u)] ∧ u ∈ F.L i := by
  let q := d.getLast hd
  have hq_false : q.1 = false := hlast
  rcases hval q (List.getLast_mem hd) with ⟨m, hm, hq_L⟩
  rw [Finset.mem_Icc] at hm; simp only [hq_false, Bool.false_eq_true, ↓reduceIte] at hq_L
  have hsplit : d.dropLast ++ [q] = d := List.dropLast_append_getLast hd
  rcases hinit : d.dropLast with _ | ⟨p₁, init'⟩
  · rw [hinit, List.nil_append] at hsplit
    rcases q with ⟨bq, uq⟩; dsimp only at hq_false; subst hq_false; rw [← hsplit] at hflat
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hflat; subst hflat
    have him := (F.length_of_mem_union hi₁ hi₂ hu).symm.trans (F.length_of_mem_L hm.1 hm.2 hq_L)
    subst him; exact ⟨hsplit.symm, hq_L⟩
  · exfalso
    have hp₁_pos := (hval.length_pos
      (by rw [← hsplit, hinit]; exact List.mem_append_left _ List.mem_cons_self)).1
    have hq_suf : q.2 <:+ u := hflat ▸ getLast_snd_suffix_flatten hd
    have hq_lt : q.2.length < u.length := by
      rw [← hflat, ← hsplit, hinit, List.map_append, List.flatten_append, List.length_append,
        List.map_cons, List.flatten_cons, List.length_append, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil]; omega
    have hu_ext : u ∈ F.lrExtendedSet :=
      (Finset.mem_union.mp hu).elim (F.mem_lrExtendedSet_of_mem_L hi₁ hi₂)
        (F.mem_lrExtendedSet_of_mem_R hi₁ hi₂)
    exact F.not_mem_L_isProperSuffix_lrExtendedSet hm.1 hm.2 hq_L hu_ext hq_suf
      (fun h ↦ lt_irrefl _ (h ▸ hq_lt))

/-- For any valid decomposition `d` with no mergeable pairs (`NoMergeDecomp k d`), iterating
`decompStep F` `m` times on the flattened word `(d.map Prod.snd).flatten` distributes blockwise
across the elements of `d`. -/
lemma decompIter_flatten_of_isValidDecomp_of_noMergeDecomp {F : LRFamily α k}
    {d : List (Bool × List α)} (hval : IsValidDecomp F d) (hnm : NoMergeDecomp k d) (m : ℕ) :
    decompIter F m ((d.map Prod.snd).flatten) = (d.map (fun p ↦ decompIter F m p.2)).flatten := by
  induction m with
  | zero =>
    induction d with
    | nil => simp
    | cons p rest ih =>
      simp only [decompIter_zero, List.map_cons, List.flatten_cons, initDecomp_append]
      rw [← decompIter_zero F ((rest.map Prod.snd).flatten),
        ih (isValidDecomp_cons_iff.mp hval).2]; · simp only [decompIter_zero]
      rcases rest with _ | ⟨q, rest'⟩; · trivial
      rcases p with ⟨bp, up⟩; rcases q with ⟨bq, uq⟩
      cases bp <;> cases bq <;>
        first | exact hnm | exact (noMergeDecomp_false_true_cons k up uq rest').mp hnm |>.2
  | succ m ih =>
    rw [decompIter_succ, ih]; clear ih
    induction d with
    | nil => simp
    | cons p₁ rest ih_d =>
      rcases rest with _ | ⟨p₂, rest'⟩; · simp [decompIter_succ]
      have hval₁ := (isValidDecomp_cons_iff.mp hval).1
      have hval_rest := (isValidDecomp_cons_iff.mp hval).2
      have hval₂ := (isValidDecomp_cons_iff.mp hval_rest).1
      have hnm_rest : NoMergeDecomp k (p₂ :: rest') := by
        rcases p₁ with ⟨b₁, u₁⟩; rcases p₂ with ⟨b₂, u₂⟩
        cases b₁ <;> cases b₂ <;>
          first | exact hnm | exact (noMergeDecomp_false_true_cons k u₁ u₂ rest').mp hnm |>.2
      change decompStep F (decompIter F m p₁.2 ++
          ((p₂ :: rest').map (fun p ↦ decompIter F m p.2)).flatten) =
        decompIter F (m + 1) p₁.2 ++
          ((p₂ :: rest').map (fun p ↦ decompIter F (m + 1) p.2)).flatten
      rw [decompStep_append_of_no_boundary_merge]
      · rw [decompIter_succ, ih_d hval_rest hnm_rest]
      · intro h₁ h₂ hlast hhead
        rcases hval₁ with ⟨i₁, hi₁, hmem₁⟩; rw [Finset.mem_Icc] at hi₁
        rcases hval₂ with ⟨i₂, hi₂, hmem₂⟩; rw [Finset.mem_Icc] at hi₂
        have hk : 1 ≤ k := hi₁.1.trans hi₁.2
        have hu₁ : p₁.2 ∈ F.L i₁ ∪ F.R i₁ := by
          split_ifs at hmem₁; · exact Finset.mem_union_right _ hmem₁
          · exact Finset.mem_union_left _ hmem₁
        have hu₂ : p₂.2 ∈ F.L i₂ ∪ F.R i₂ := by
          split_ifs at hmem₂; · exact Finset.mem_union_right _ hmem₂
          · exact Finset.mem_union_left _ hmem₂
        have hsingle₁ := eq_singleton_false_of_getLast_false hi₁.1 hi₁.2 hu₁
          (isValidDecomp_decompIter F hk m p₁.2) (flatten_decompIter F m p₁.2) h₁ hlast
        have hd₂_ne := ne_nil_of_flatten_mem_union hi₂.1 hi₂.2 hu₂ (flatten_decompIter F m p₂.2)
        have hhead_eq : (((p₂ :: rest').map (fun p ↦ decompIter F m p.2)).flatten).head h₂ =
            (decompIter F m p₂.2).head hd₂_ne := by
          simp only [List.map_cons, List.flatten_cons]; exact List.head_append_of_ne_nil hd₂_ne
        have hsingle₂ := eq_singleton_true_of_head_true hi₂.1 hi₂.2 hu₂
          (isValidDecomp_decompIter F hk m p₂.2) (flatten_decompIter F m p₂.2)
          hd₂_ne (hhead_eq ▸ hhead)
        have hp₁_false : p₁.1 = false := by
          rcases h : p₁.1; · rfl
          simp only [h, ↓reduceIte] at hmem₁
          exact False.elim
            (Finset.disjoint_left.mp (F.disjoint_L_R i₁ hi₁.1 hi₁.2) hsingle₁.2 hmem₁)
        have hp₂_true : p₂.1 = true := by
          rcases h : p₂.1; swap; · rfl
          simp only [h, Bool.false_eq_true, ↓reduceIte] at hmem₂
          exact False.elim
            (Finset.disjoint_left.mp (F.disjoint_L_R i₂ hi₂.1 hi₂.2) hmem₂ hsingle₂.2)
        rw [show (decompIter F m p₁.2).getLast h₁ = (false, p₁.2) by simp [hsingle₁.1],
          show (((p₂ :: rest').map (fun p ↦ decompIter F m p.2)).flatten).head h₂ = (true, p₂.2)
            by rw [hhead_eq]; simp [hsingle₂.1]]
        rcases p₁ with ⟨b₁, u₁⟩; rcases p₂ with ⟨b₂, u₂⟩
        dsimp only at hp₁_false hp₂_true ⊢; subst hp₁_false hp₂_true
        exact ((noMergeDecomp_false_true_cons k u₁ u₂ rest').mp hnm).1

/-- Fundamental fixed-point theorem for `terminalDecomp`: if `d` is a valid decomposition for
`F : LRFamily α k` and no adjacent `(false, u), (true, v)` pair in `d` has
`u.length + v.length ≤ k`, then `terminalDecomp F ((d.map Prod.snd).flatten) = d`. -/
theorem terminalDecomp_of_isValidDecomp_of_noMergeDecomp {F : LRFamily α k}
    {d : List (Bool × List α)} (hval : IsValidDecomp F d) (hnm : NoMergeDecomp k d) :
    terminalDecomp F ((d.map Prod.snd).flatten) = d := by
  rw [terminalDecomp_def, decompIter_flatten_of_isValidDecomp_of_noMergeDecomp hval hnm]
  have hpoint : ∀ p ∈ d, decompIter F ((d.map Prod.snd).flatten).length p.2 = [p] := by
    intro p hp
    rw [decompIter_eq_terminalDecomp_of_le F p.2 (length_le_flatten_of_mem hp)]
    rcases hval p hp with ⟨i, hi, hmem⟩; rw [Finset.mem_Icc] at hi
    rcases p with ⟨b, u⟩; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmem
    · exact F.terminalDecomp_of_mem_L hi.1 hi.2 hmem
    · exact F.terminalDecomp_of_mem_R hi.1 hi.2 hmem
  rw [List.map_congr_left hpoint]; clear hval hnm hpoint
  induction d with
  | nil => rfl
  | cons p rest ih => simp [ih]

/-- Every nonempty proper prefix `y` of a word `u ∈ F.L m ∪ F.R m` (`1 ≤ m ≤ k`) decomposes into
a nonempty valid decomposition of `false`-tagged blocks (`L`-blocks) of length strictly less than
`m`. -/
lemma LRFamily.exists_false_decomp_of_isProperPrefix (F : LRFamily α k) {m : ℕ}
    (hm₁ : 1 ≤ m) (hm₂ : m ≤ k) {u y : List α} (hu : u ∈ F.L m ∪ F.R m)
    (hy : y ≠ []) (hpre : y <+: u) (hne : y ≠ u) :
    ∃ d : List (Bool × List α), d ≠ [] ∧ IsValidDecomp F d ∧
      (∀ p ∈ d, p.1 = false ∧ p.2.length < m) ∧ (d.map Prod.snd).flatten = y := by
  induction m using Nat.strongRecOn generalizing u y with
  | ind m ih =>
    have hu_len : u.length = m := F.length_of_mem_union hm₁ hm₂ hu
    have hy_pos : 1 ≤ y.length := List.length_pos_of_ne_nil hy
    have hy_lt : y.length < m :=
      hu_len ▸ lt_of_le_of_ne hpre.length_le (fun h ↦ hne (hpre.eq_of_length h))
    rw [F.union_succ m (by omega) hm₂, Finset.mem_biUnion] at hu
    rcases hu with ⟨j, hj, hu_mul⟩; rw [Finset.mem_Icc] at hj
    rcases mem_wordSetMul.mp hu_mul with ⟨l, hl, r, hr, rfl⟩
    have hl_len : l.length = j := F.length_of_mem_L hj.1 (by omega) hl
    have hr_len : r.length = m - j := F.length_of_mem_R (by omega) (by omega) hr
    rcases lt_trichotomy y.length j with hlt | heq | hgt
    · obtain ⟨d, hd_ne, hval, hall, hflat⟩ :=
        ih j (by omega) hj.1 (by omega) (Finset.mem_union_left _ hl) hy
          (prefix_of_prefix_append_le hpre (by omega)) (fun h ↦ lt_irrefl _ (hl_len ▸ h ▸ hlt))
      exact ⟨d, hd_ne, hval, fun p hp ↦ ⟨(hall p hp).1, (hall p hp).2.trans (by omega)⟩, hflat⟩
    · have hy_eq_l : y = l := (prefix_of_prefix_append_le hpre (by omega)).eq_of_length
        (heq.trans hl_len.symm)
      subst hy_eq_l
      exact ⟨[(false, y)], List.cons_ne_nil _ _, isValidDecomp_cons_iff.mpr
        ⟨⟨j, Finset.mem_Icc.mpr ⟨hj.1, by omega⟩, hl⟩, isValidDecomp_nil F⟩,
        fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; dsimp only; exact ⟨rfl, by omega⟩,
        by simp⟩
    · obtain ⟨hy_eq, hz_pre_r⟩ := drop_prefix_of_prefix_append_gt hpre (hl_len.symm ▸ hgt)
      have hz_len : (y.drop l.length).length = y.length - j := by simp [hl_len]
      obtain ⟨d, _, hval, hall, hflat⟩ :=
        ih (m - j) (by omega) (by omega) (by omega) (Finset.mem_union_right _ hr)
          (List.ne_nil_of_length_pos (by omega)) hz_pre_r
          (by intro h; have := congrArg List.length h; omega)
      refine ⟨(false, l) :: d, List.cons_ne_nil _ _, isValidDecomp_cons_iff.mpr
        ⟨⟨j, Finset.mem_Icc.mpr ⟨hj.1, by omega⟩, hl⟩, hval⟩, ?_, by simp [hflat, hy_eq]⟩
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · dsimp only; exact ⟨rfl, by omega⟩
      · exact ⟨(hall p hp').1, (hall p hp').2.trans (by omega)⟩

/-- Every nonempty proper suffix `y` of a word `u ∈ F.L m ∪ F.R m` (`1 ≤ m ≤ k`) decomposes into
a nonempty valid decomposition of `true`-tagged blocks (`R`-blocks) of length strictly less than
`m`. -/
lemma LRFamily.exists_true_decomp_of_isProperSuffix (F : LRFamily α k) {m : ℕ}
    (hm₁ : 1 ≤ m) (hm₂ : m ≤ k) {u y : List α} (hu : u ∈ F.L m ∪ F.R m)
    (hy : y ≠ []) (hsuf : y <:+ u) (hne : y ≠ u) :
    ∃ d : List (Bool × List α), d ≠ [] ∧ IsValidDecomp F d ∧
      (∀ p ∈ d, p.1 = true ∧ p.2.length < m) ∧ (d.map Prod.snd).flatten = y := by
  induction m using Nat.strongRecOn generalizing u y with
  | ind m ih =>
    have hu_len : u.length = m := F.length_of_mem_union hm₁ hm₂ hu
    have hy_pos : 1 ≤ y.length := List.length_pos_of_ne_nil hy
    have hy_lt : y.length < m :=
      hu_len ▸ lt_of_le_of_ne hsuf.length_le (fun h ↦ hne (hsuf.eq_of_length h))
    rw [F.union_succ m (by omega) hm₂, Finset.mem_biUnion] at hu
    rcases hu with ⟨j, hj, hu_mul⟩; rw [Finset.mem_Icc] at hj
    rcases mem_wordSetMul.mp hu_mul with ⟨l, hl, r, hr, rfl⟩
    have hl_len : l.length = j := F.length_of_mem_L hj.1 (by omega) hl
    have hr_len : r.length = m - j := F.length_of_mem_R (by omega) (by omega) hr
    rcases lt_trichotomy y.length (m - j) with hlt | heq | hgt
    · obtain ⟨d, hd_ne, hval, hall, hflat⟩ :=
        ih (m - j) (by omega) (by omega) (by omega) (Finset.mem_union_right _ hr)
          hy (suffix_of_suffix_append_le hsuf (by omega))
          (fun h ↦ lt_irrefl _ (hr_len ▸ h ▸ hlt))
      exact ⟨d, hd_ne, hval, fun p hp ↦ ⟨(hall p hp).1, (hall p hp).2.trans (by omega)⟩, hflat⟩
    · have hy_eq_r : y = r := (suffix_of_suffix_append_le hsuf (by omega)).eq_of_length
        (heq.trans hr_len.symm)
      subst hy_eq_r
      exact ⟨[(true, y)], List.cons_ne_nil _ _, isValidDecomp_cons_iff.mpr
        ⟨⟨m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hr⟩, isValidDecomp_nil F⟩,
        fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; dsimp only; exact ⟨rfl, by omega⟩,
        by simp⟩
    · obtain ⟨hy_eq, hz_suf_l⟩ := take_suffix_of_suffix_append_gt hsuf (hr_len.symm ▸ hgt)
      have hz_len : (y.take (y.length - r.length)).length = y.length - (m - j) :=
        hr_len ▸ List.length_take_of_le (by omega)
      obtain ⟨d, hd_ne, hval, hall, hflat⟩ :=
        ih j (by omega) hj.1 (by omega) (Finset.mem_union_left _ hl)
          (List.ne_nil_of_length_pos (by omega)) hz_suf_l
          (by intro h; have := congrArg List.length h; omega)
      refine ⟨d ++ [(true, r)], List.append_ne_nil_of_left_ne_nil hd_ne _, ?_, ?_,
        by simp [hflat, hy_eq]⟩
      · intro p hp; rcases List.mem_append.mp hp with hp₁ | hp₂; · exact hval p hp₁
        rcases List.mem_singleton.mp hp₂ with rfl
        exact ⟨m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hr⟩
      · intro p hp; rcases List.mem_append.mp hp with hp₁ | hp₂
        · exact ⟨(hall p hp₁).1, (hall p hp₁).2.trans (by omega)⟩
        · rcases List.mem_singleton.mp hp₂ with rfl; dsimp only; exact ⟨rfl, by omega⟩

/-- Every prefix `p` of `(d.map Prod.snd).flatten ++ r` of length strictly less than
`((d.map Prod.snd).flatten ++ r).length`, where `d` is an all-`false` valid decomposition and
`r ∈ F.L m ∪ F.R m` (`1 ≤ m ≤ k`), has an all-`false` valid decomposition. -/
lemma exists_false_decomp_of_prefix_append_block {F : LRFamily α k} {d : List (Bool × List α)}
    (hval : IsValidDecomp F d) (hfalse : ∀ q ∈ d, q.1 = false)
    {m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ k) {r : List α} (hr : r ∈ F.L m ∪ F.R m)
    {p : List α} (hpre : p <+: (d.map Prod.snd).flatten ++ r)
    (hlt : p.length < ((d.map Prod.snd).flatten ++ r).length) :
    ∃ d_p : List (Bool × List α),
      IsValidDecomp F d_p ∧ (∀ q ∈ d_p, q.1 = false) ∧ (d_p.map Prod.snd).flatten = p := by
  induction d generalizing p with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.nil_append] at hpre hlt
    by_cases hp : p = []
    · subst hp; exact ⟨[], isValidDecomp_nil F, fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
    · obtain ⟨d_p, _, hval_p, hall_p, hflat_p⟩ :=
        F.exists_false_decomp_of_isProperPrefix hm₁ hm₂ hr hp hpre (fun h ↦ lt_irrefl _ (h ▸ hlt))
      exact ⟨d_p, hval_p, fun q hq ↦ (hall_p q hq).1, hflat_p⟩
  | cons x rest ih =>
    rw [isValidDecomp_cons_iff] at hval; have hx := hfalse x List.mem_cons_self
    rcases x with ⟨bx, u⟩; dsimp only at hx; subst hx
    rcases hval.1 with ⟨m₀, hm₀, hu⟩; rw [Finset.mem_Icc] at hm₀
    simp only [Bool.false_eq_true, ↓reduceIte] at hu
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hpre hlt
    by_cases hp : p = []
    · subst hp; exact ⟨[], isValidDecomp_nil F, fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
    · rcases lt_trichotomy p.length u.length with hlt_u | heq_u | hgt_u
      · obtain ⟨d_p, _, hval_p, hall_p, hflat_p⟩ :=
          F.exists_false_decomp_of_isProperPrefix hm₀.1 hm₀.2 (Finset.mem_union_left _ hu)
            hp (prefix_of_prefix_append_le hpre (by omega)) (fun h ↦ lt_irrefl _ (h ▸ hlt_u))
        exact ⟨d_p, hval_p, fun q hq ↦ (hall_p q hq).1, hflat_p⟩
      · have hp_eq : p = u := (prefix_of_prefix_append_le hpre (by omega)).eq_of_length heq_u
        subst hp_eq
        exact ⟨[(false, p)], isValidDecomp_cons_iff.mpr
          ⟨⟨m₀, Finset.mem_Icc.mpr hm₀, hu⟩, isValidDecomp_nil F⟩,
          fun q hq ↦ by rcases List.mem_singleton.mp hq with rfl; rfl, by simp⟩
      · obtain ⟨hp_eq, hz_pre⟩ := drop_prefix_of_prefix_append_gt hpre hgt_u
        have hz_lt : (p.drop u.length).length < ((rest.map Prod.snd).flatten ++ r).length := by
          rw [List.length_drop]; rw [List.length_append] at hlt; omega
        obtain ⟨d_z, hval_z, hall_z, hflat_z⟩ :=
          ih hval.2 (fun q hq ↦ hfalse q (List.mem_cons_of_mem _ hq)) hz_pre hz_lt
        exact ⟨(false, u) :: d_z, isValidDecomp_cons_iff.mpr
          ⟨⟨m₀, Finset.mem_Icc.mpr hm₀, hu⟩, hval_z⟩,
          fun q hq ↦ (List.mem_cons.mp hq).elim (fun h ↦ h ▸ rfl) (hall_z q),
          by simp [hflat_z, hp_eq]⟩

/-- Every suffix `s` of `l ++ (d.map Prod.snd).flatten` of length strictly less than
`(l ++ (d.map Prod.snd).flatten).length`, where `d` is an all-`true` valid decomposition and
`l ∈ F.L m ∪ F.R m` (`1 ≤ m ≤ k`), has an all-`true` valid decomposition. -/
lemma exists_true_decomp_of_suffix_block_append {F : LRFamily α k} {d : List (Bool × List α)}
    (hval : IsValidDecomp F d) (htrue : ∀ q ∈ d, q.1 = true)
    {m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ k) {l : List α} (hl : l ∈ F.L m ∪ F.R m)
    {s : List α} (hsuf : s <:+ l ++ (d.map Prod.snd).flatten)
    (hlt : s.length < (l ++ (d.map Prod.snd).flatten).length) :
    ∃ d_s : List (Bool × List α),
      IsValidDecomp F d_s ∧ (∀ q ∈ d_s, q.1 = true) ∧ (d_s.map Prod.snd).flatten = s := by
  induction d generalizing m l s with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.append_nil] at hsuf hlt
    by_cases hs : s = []
    · subst hs; exact ⟨[], isValidDecomp_nil F, fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
    · obtain ⟨d_s, _, hval_s, hall_s, hflat_s⟩ :=
        F.exists_true_decomp_of_isProperSuffix hm₁ hm₂ hl hs hsuf (fun h ↦ lt_irrefl _ (h ▸ hlt))
      exact ⟨d_s, hval_s, fun q hq ↦ (hall_s q hq).1, hflat_s⟩
  | cons x rest ih =>
    have hval_all := hval
    rw [isValidDecomp_cons_iff] at hval; have hx := htrue x List.mem_cons_self
    rcases x with ⟨bx, u⟩; dsimp only at hx; subst hx
    rcases hval.1 with ⟨m₀, hm₀, hu⟩; rw [Finset.mem_Icc] at hm₀; simp only [↓reduceIte] at hu
    set v := (((true, u) :: rest).map Prod.snd).flatten
    rcases lt_trichotomy s.length v.length with hlt_v | heq_v | hgt_v
    · exact ih hval.2 (fun q hq ↦ htrue q (List.mem_cons_of_mem _ hq)) hm₀.1 hm₀.2
        (Finset.mem_union_right _ hu) (suffix_of_suffix_append_le hsuf hlt_v.le) hlt_v
    · have hs_eq : s = v := (suffix_of_suffix_append_le hsuf heq_v.le).eq_of_length heq_v
      exact ⟨(true, u) :: rest, hval_all, htrue, hs_eq.symm⟩
    · obtain ⟨hs_eq, hz_suf⟩ := take_suffix_of_suffix_append_gt hsuf hgt_v
      have hz_len : (s.take (s.length - v.length)).length = s.length - v.length :=
        List.length_take_of_le (by omega)
      have hlt' : s.length < l.length + v.length := by rw [← List.length_append]; exact hlt
      obtain ⟨d_z, _, hval_z, hall_z, hflat_z⟩ :=
        F.exists_true_decomp_of_isProperSuffix hm₁ hm₂ hl
          (List.ne_nil_of_length_pos (by omega)) hz_suf
          (by intro h; have := congrArg List.length h; omega)
      exact ⟨d_z ++ ((true, u) :: rest),
        fun q hq ↦ (List.mem_append.mp hq).elim (hval_z q) (hval_all q),
        fun q hq ↦ (List.mem_append.mp hq).elim (fun h ↦ (hall_z q h).1) (htrue q),
        by rw [List.map_append, List.flatten_append, hflat_z]; exact hs_eq⟩

/-- A nonempty word `y` cannot simultaneously have an all-`false` valid decomposition and an
all-`true` valid decomposition. -/
lemma not_false_decomp_and_true_decomp {F : LRFamily α k} {y : List α} (hy : y ≠ [])
    {d₁ d₂ : List (Bool × List α)}
    (hval₁ : IsValidDecomp F d₁) (hfalse : ∀ q ∈ d₁, q.1 = false)
    (hflat₁ : (d₁.map Prod.snd).flatten = y)
    (hval₂ : IsValidDecomp F d₂) (htrue : ∀ q ∈ d₂, q.1 = true)
    (hflat₂ : (d₂.map Prod.snd).flatten = y) : False := by
  have hd_eq : d₁ = d₂ :=
    (hflat₁ ▸ terminalDecomp_of_isValidDecomp_of_noMergeDecomp hval₁
      (noMergeDecomp_of_forall_false k hfalse)).symm.trans
    (hflat₂ ▸ terminalDecomp_of_isValidDecomp_of_noMergeDecomp hval₂
      (noMergeDecomp_of_forall_true k htrue))
  rcases d₁ with _ | ⟨p, rest⟩
  · simp only [List.map_nil, List.flatten_nil] at hflat₁; exact hy hflat₁.symm
  · exact Bool.false_ne_true ((hfalse p List.mem_cons_self).symm.trans
      (htrue p (hd_eq ▸ List.mem_cons_self)))

end StructuralDecomp

/-! ### 2. Construction 2 (`oneKCode`) and Corollary 1 (`card_oneKCode`) -/

section OneKCode
variable {α : Type*} [Fintype α] [DecidableEq α] {n k : ℕ}

/-- Ordered list of block word sets for `(1, k)`-overlap-free codeword construction. -/
def oneKBlockList (F : LRFamily α k) (s j : ℕ) (c : Composition (n - s)) (i : ℕ) :
    List (Finset (List α)) :=
  ((c.blocks.take i).map F.L) ++ [F.L j, F.R (s - j)] ++ ((c.blocks.drop i).map F.R)

lemma oneKBlockList_def (F : LRFamily α k) (s j : ℕ) (c : Composition (n - s)) (i : ℕ) :
    oneKBlockList F s j c i =
      ((c.blocks.take i).map F.L) ++ [F.L j, F.R (s - j)] ++ ((c.blocks.drop i).map F.R) := by rfl

/-- Single concatenation term of `oneKCode n k F`. -/
def oneKTerm (F : LRFamily α k) (s j : ℕ) (c : Composition (n - s)) (i : ℕ) : Finset (List α) :=
  wordListProd (oneKBlockList F s j c i)
lemma oneKTerm_def (F : LRFamily α k) (s j : ℕ) (c : Composition (n - s)) (i : ℕ) :
    oneKTerm F s j c i = wordListProd (oneKBlockList F s j c i) := by rfl

/-- The `(1, k)`-overlap-free block code `oneKCode n k F` of length `n` from `F : LRFamily α k`. -/
def oneKCode (n k : ℕ) (F : LRFamily α k) : Finset (List α) :=
  (Finset.Icc (k + 1) n).biUnion (fun s ↦ (Finset.Icc (s - k) k).biUnion (fun j ↦
    (Finset.univ : Finset (Composition (n - s))).biUnion (fun c ↦
      (Finset.Icc 0 c.length).biUnion (fun i ↦ oneKTerm F s j c i))))

lemma oneKCode_def (n k : ℕ) (F : LRFamily α k) :
    oneKCode n k F = (Finset.Icc (k + 1) n).biUnion (fun s ↦
      (Finset.Icc (s - k) k).biUnion (fun j ↦
        (Finset.univ : Finset (Composition (n - s))).biUnion (fun c ↦
          (Finset.Icc 0 c.length).biUnion (fun i ↦ oneKTerm F s j c i)))) := by rfl

private lemma forall₂_append {α' β' : Type*} {R : α' → β' → Prop}
    {l₁ l₂ : List α'} {m₁ m₂ : List β'}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact List.Forall₂.cons hr ih

omit [Fintype α] [DecidableEq α] in
private lemma forall₂_map_block (S : ℕ → Finset (List α))
    (hS : ∀ a ∈ Finset.Icc 1 k, ∀ u ∈ S a, u.length = a) (blks : List ℕ)
    (hblks : ∀ a ∈ blks, 1 ≤ a ∧ a ≤ k) :
    List.Forall₂ (fun A a ↦ ∀ u ∈ A, u.length = a) (blks.map S) blks := by
  induction blks with
  | nil => exact List.Forall₂.nil
  | cons a rest ih =>
    exact List.Forall₂.cons (hS a (Finset.mem_Icc.mpr (hblks a List.mem_cons_self)))
      (ih (fun b hb ↦ hblks b (List.mem_cons_of_mem _ hb)))

private lemma forall₂_oneKBlockList (F : LRFamily α k) {s j : ℕ}
    (hs : s ∈ Finset.Icc (k + 1) n) (hj : j ∈ Finset.Icc (s - k) k)
    (hn : n ≤ 2 * k + 1) (c : Composition (n - s)) (i : ℕ) :
    List.Forall₂ (fun S a ↦ ∀ u ∈ S, u.length = a) (oneKBlockList F s j c i)
      ((c.blocks.take i) ++ [j, s - j] ++ (c.blocks.drop i)) := by
  rw [Finset.mem_Icc] at hs hj
  have hblk : ∀ a ∈ c.blocks, 1 ≤ a ∧ a ≤ k :=
    fun a ha ↦ ⟨c.one_le_blocks ha, (c.blocks_le ha).trans (by omega)⟩
  have htake := forall₂_map_block F.L
    (fun a ha _ hu ↦ F.length_of_mem_L (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2 hu)
    (c.blocks.take i) (fun a ha ↦ hblk a (List.mem_of_mem_take ha))
  have hdrop := forall₂_map_block F.R
    (fun a ha _ hu ↦ F.length_of_mem_R (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2 hu)
    (c.blocks.drop i) (fun a ha ↦ hblk a (List.mem_of_mem_drop ha))
  have hmid : List.Forall₂ (fun S a ↦ ∀ u ∈ S, u.length = a) [F.L j, F.R (s - j)] [j, s - j] :=
    List.Forall₂.cons (fun u hu ↦ F.length_of_mem_L (by omega) hj.2 hu)
      (List.Forall₂.cons (fun v hv ↦ F.length_of_mem_R (by omega) (by omega) hv) List.Forall₂.nil)
  exact forall₂_append (forall₂_append htake hmid) hdrop

/-- Every word in `oneKTerm F s j c i` has length `n`. -/
lemma length_of_mem_oneKTerm {F : LRFamily α k} {s j : ℕ}
    (hs : s ∈ Finset.Icc (k + 1) n) (hj : j ∈ Finset.Icc (s - k) k)
    (hn : n ≤ 2 * k + 1) {c : Composition (n - s)} {i : ℕ}
    {w : List α} (hw : w ∈ oneKTerm F s j c i) : w.length = n := by
  have hlen := length_of_mem_wordListProd (forall₂_oneKBlockList F hs hj hn c i) hw
  rw [Finset.mem_Icc] at hs hj
  have hsum : (c.blocks.take i).sum + (c.blocks.drop i).sum = n - s := by
    rw [← List.sum_append, List.take_append_drop, c.blocks_sum]
  simp only [List.sum_append, List.sum_cons, List.sum_nil] at hlen; omega

/-- Every codeword in `oneKCode n k F` has length `n`. -/
lemma length_of_mem_oneKCode {F : LRFamily α k} (hn : n ≤ 2 * k + 1)
    {w : List α} (hw : w ∈ oneKCode n k F) : w.length = n := by
  simp only [oneKCode_def, Finset.mem_biUnion] at hw
  rcases hw with ⟨s, hs, j, hj, c, _, i, _, hw_term⟩
  exact length_of_mem_oneKTerm hs hj hn hw_term

/-- Exact cardinality of a single term `oneKTerm F s j c i`. -/
lemma card_oneKTerm (F : LRFamily α k) {s j : ℕ}
    (hs : s ∈ Finset.Icc (k + 1) n) (hj : j ∈ Finset.Icc (s - k) k)
    (hn : n ≤ 2 * k + 1) (c : Composition (n - s)) (i : ℕ) :
    (oneKTerm F s j c i).card =
      ((c.blocks.take i).map (fun a ↦ (F.L a).card)).prod *
        (F.L j).card * (F.R (s - j)).card *
        ((c.blocks.drop i).map (fun a ↦ (F.R a).card)).prod := by
  rw [oneKTerm_def, card_wordListProd_of_lengths (forall₂_oneKBlockList F hs hj hn c i)]
  simp only [oneKBlockList_def, List.map_append, List.map_map, List.prod_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Function.comp_def,
    mul_assoc]

private lemma exists_false_decomp_of_mem_wordListProd_map_L (F : LRFamily α k) {blks : List ℕ}
    (hblks : ∀ a ∈ blks, 1 ≤ a ∧ a ≤ k) {u : List α} (hu : u ∈ wordListProd (blks.map F.L)) :
    ∃ d : List (Bool × List α),
      IsValidDecomp F d ∧ (∀ p ∈ d, p.1 = false) ∧
        d.map (fun p ↦ p.2.length) = blks ∧ (d.map Prod.snd).flatten = u := by
  induction blks generalizing u with
  | nil =>
    simp only [List.map_nil, wordListProd_nil, Finset.mem_singleton] at hu; subst hu
    exact ⟨[], isValidDecomp_nil F, fun _ h ↦ False.elim (List.not_mem_nil h), rfl, rfl⟩
  | cons a rest ih =>
    simp only [List.map_cons, wordListProd_cons, mem_wordSetMul] at hu
    rcases hu with ⟨x, hx, y, hy, rfl⟩; have ha := hblks a List.mem_cons_self
    obtain ⟨d_rest, hval_rest, hfalse_rest, hlen_rest, hflat_rest⟩ :=
      ih (fun b hb ↦ hblks b (List.mem_cons_of_mem _ hb)) hy
    exact ⟨(false, x) :: d_rest,
      isValidDecomp_cons_iff.mpr ⟨⟨a, Finset.mem_Icc.mpr ha, hx⟩, hval_rest⟩,
      fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ rfl) (hfalse_rest p),
      by simp [F.length_of_mem_L ha.1 ha.2 hx, hlen_rest], by simp [hflat_rest]⟩

private lemma exists_true_decomp_of_mem_wordListProd_map_R (F : LRFamily α k) {blks : List ℕ}
    (hblks : ∀ a ∈ blks, 1 ≤ a ∧ a ≤ k) {v : List α} (hv : v ∈ wordListProd (blks.map F.R)) :
    ∃ d : List (Bool × List α),
      IsValidDecomp F d ∧ (∀ p ∈ d, p.1 = true) ∧
        d.map (fun p ↦ p.2.length) = blks ∧ (d.map Prod.snd).flatten = v := by
  induction blks generalizing v with
  | nil =>
    simp only [List.map_nil, wordListProd_nil, Finset.mem_singleton] at hv; subst hv
    exact ⟨[], isValidDecomp_nil F, fun _ h ↦ False.elim (List.not_mem_nil h), rfl, rfl⟩
  | cons a rest ih =>
    simp only [List.map_cons, wordListProd_cons, mem_wordSetMul] at hv
    rcases hv with ⟨x, hx, y, hy, rfl⟩; have ha := hblks a List.mem_cons_self
    obtain ⟨d_rest, hval_rest, htrue_rest, hlen_rest, hflat_rest⟩ :=
      ih (fun b hb ↦ hblks b (List.mem_cons_of_mem _ hb)) hy
    exact ⟨(true, x) :: d_rest,
      isValidDecomp_cons_iff.mpr ⟨⟨a, Finset.mem_Icc.mpr ha, hx⟩, hval_rest⟩,
      fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ rfl) (htrue_rest p),
      by simp [F.length_of_mem_R ha.1 ha.2 hx, hlen_rest], by simp [hflat_rest]⟩

/-- Canonical decomposition of any word `w ∈ oneKTerm F s j c i` into an all-`false` prefix list
`d_L`, the middle blocks `u_j ∈ F.L j` and `v_r ∈ F.R (s - j)`, and an all-`true` suffix list
`d_R`, with `terminalDecomp F w = d_L ++ [(false, u_j), (true, v_r)] ++ d_R`. -/
lemma exists_canonical_decomp_of_mem_oneKTerm {F : LRFamily α k} {s j : ℕ}
    (hs : s ∈ Finset.Icc (k + 1) n) (hj : j ∈ Finset.Icc (s - k) k)
    (hn : n ≤ 2 * k + 1) {c : Composition (n - s)} {i : ℕ}
    {w : List α} (hw : w ∈ oneKTerm F s j c i) :
    ∃ (d_L d_R : List (Bool × List α)) (u_j v_r : List α),
      IsValidDecomp F d_L ∧ (∀ p ∈ d_L, p.1 = false) ∧
      d_L.map (fun p ↦ p.2.length) = c.blocks.take i ∧
      u_j ∈ F.L j ∧ v_r ∈ F.R (s - j) ∧
      IsValidDecomp F d_R ∧ (∀ p ∈ d_R, p.1 = true) ∧
      d_R.map (fun p ↦ p.2.length) = c.blocks.drop i ∧
      w = (d_L.map Prod.snd).flatten ++ u_j ++ v_r ++ (d_R.map Prod.snd).flatten ∧
      terminalDecomp F w = d_L ++ [(false, u_j), (true, v_r)] ++ d_R := by
  rw [Finset.mem_Icc] at hs hj
  have hblk_bounds : ∀ a ∈ c.blocks, 1 ≤ a ∧ a ≤ k :=
    fun a ha ↦ ⟨c.one_le_blocks ha, (c.blocks_le ha).trans (by omega)⟩
  rw [oneKTerm_def, oneKBlockList_def, wordListProd_append, wordListProd_append,
    mem_wordSetMul] at hw
  rcases hw with ⟨u_mid, hu_mid, v_R, hv_R, rfl⟩
  rw [mem_wordSetMul] at hu_mid; rcases hu_mid with ⟨u_L, hu_L, uv, huv, rfl⟩
  simp only [wordListProd_cons, wordListProd_nil, wordSetMul_singleton_nil,
    mem_wordSetMul] at huv; rcases huv with ⟨u_j, hu_j, v_r, hv_r, rfl⟩
  obtain ⟨d_L, hval_L, hfalse_L, hlen_L, hflat_L⟩ :=
    exists_false_decomp_of_mem_wordListProd_map_L F
      (fun a ha ↦ hblk_bounds a (List.mem_of_mem_take ha)) hu_L
  obtain ⟨d_R, hval_R, htrue_R, hlen_R, hflat_R⟩ :=
    exists_true_decomp_of_mem_wordListProd_map_R F
      (fun a ha ↦ hblk_bounds a (List.mem_of_mem_drop ha)) hv_R
  have huj_len : u_j.length = j := F.length_of_mem_L (by omega) hj.2 hu_j
  have hvr_len : v_r.length = s - j := F.length_of_mem_R (by omega) (by omega) hv_r
  let d := d_L ++ [(false, u_j), (true, v_r)] ++ d_R
  have hval_d : IsValidDecomp F d := by
    intro p hp; simp only [d, List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with hpL | (rfl | rfl) | hpR
    · exact hval_L p hpL
    · exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj.2⟩, hu_j⟩
    · exact ⟨s - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hv_r⟩
    · exact hval_R p hpR
  have hnm_d : NoMergeDecomp k d := by
    rw [show d = d_L ++ ((false, u_j) :: (true, v_r) :: d_R) by simp [d, List.append_assoc]]
    exact noMergeDecomp_false_append_of_head_false k hfalse_L
      ((noMergeDecomp_false_true_cons k u_j v_r d_R).mpr ⟨by omega,
        (noMergeDecomp_true_cons k v_r d_R).mpr (noMergeDecomp_of_forall_true k htrue_R)⟩)
      (fun _ ↦ rfl)
  refine ⟨d_L, d_R, u_j, v_r, hval_L, hfalse_L, hlen_L, hu_j, hv_r,
    hval_R, htrue_R, hlen_R, by simp [hflat_L, hflat_R, List.append_assoc], ?_⟩
  have hterm := terminalDecomp_of_isValidDecomp_of_noMergeDecomp hval_d hnm_d
  simpa [d, hflat_L, hflat_R, List.append_assoc] using hterm

/-- Every nonempty prefix `p` of length at most `k` of any codeword `w ∈ oneKCode n k F` has an
all-`false` valid decomposition. -/
lemma exists_false_decomp_of_prefix_oneKCode {F : LRFamily α k}
    (hn : n ≤ 2 * k + 1) {w : List α} (hw : w ∈ oneKCode n k F)
    {p : List α} (hp_len : p.length ≤ k) (hpre : p <+: w) :
    ∃ d_p : List (Bool × List α),
      IsValidDecomp F d_p ∧ (∀ q ∈ d_p, q.1 = false) ∧ (d_p.map Prod.snd).flatten = p := by
  simp only [oneKCode_def, Finset.mem_biUnion] at hw
  rcases hw with ⟨s, hs, j, hj, c, _, i, _, hw_term⟩
  obtain ⟨d_L, d_R, u_j, v_r, hval_L, hfalse_L, _, hu_j, hv_r, _, _, _, hw_eq, _⟩ :=
    exists_canonical_decomp_of_mem_oneKTerm hs hj hn hw_term
  rw [Finset.mem_Icc] at hs hj
  have huj_len : u_j.length = j := F.length_of_mem_L (by omega) hj.2 hu_j
  have hvr_len : v_r.length = s - j := F.length_of_mem_R (by omega) (by omega) hv_r
  let d_L' := d_L ++ [(false, u_j)]
  have hval_L' : IsValidDecomp F d_L' := fun q hq ↦ (List.mem_append.mp hq).elim (hval_L q)
    (fun h ↦ by
      rcases List.mem_singleton.mp h with rfl
      exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj.2⟩, hu_j⟩)
  have hfalse_L' : ∀ q ∈ d_L', q.1 = false := fun q hq ↦ (List.mem_append.mp hq).elim (hfalse_L q)
    (fun h ↦ by rcases List.mem_singleton.mp h with rfl; rfl)
  have hflat_L' : (d_L'.map Prod.snd).flatten = (d_L.map Prod.snd).flatten ++ u_j := by simp [d_L']
  have hlen_gt : p.length < ((d_L'.map Prod.snd).flatten ++ v_r).length := by
    rw [hflat_L', List.length_append, List.length_append, huj_len, hvr_len]; omega
  have hpre' : p <+: (d_L'.map Prod.snd).flatten ++ v_r := by
    rw [hflat_L']; exact prefix_of_prefix_append_le (hw_eq ▸ hpre) (by rw [← hflat_L']; omega)
  exact exists_false_decomp_of_prefix_append_block hval_L' hfalse_L' (by omega) (by omega)
    (Finset.mem_union_right _ hv_r) hpre' hlen_gt

/-- Every suffix `y` of length at most `k` of any codeword `w ∈ oneKCode n k F` has an
all-`true` valid decomposition. -/
lemma exists_true_decomp_of_suffix_oneKCode {F : LRFamily α k}
    (hn : n ≤ 2 * k + 1) {w : List α} (hw : w ∈ oneKCode n k F)
    {y : List α} (hy_len : y.length ≤ k) (hsuf : y <:+ w) :
    ∃ d_y : List (Bool × List α),
      IsValidDecomp F d_y ∧ (∀ q ∈ d_y, q.1 = true) ∧ (d_y.map Prod.snd).flatten = y := by
  simp only [oneKCode_def, Finset.mem_biUnion] at hw
  rcases hw with ⟨s, hs, j, hj, c, _, i, _, hw_term⟩
  obtain ⟨d_L, d_R, u_j, v_r, _, _, _, hu_j, hv_r, hval_R, htrue_R, _, hw_eq, _⟩ :=
    exists_canonical_decomp_of_mem_oneKTerm hs hj hn hw_term
  rw [Finset.mem_Icc] at hs hj
  have huj_len : u_j.length = j := F.length_of_mem_L (by omega) hj.2 hu_j
  have hvr_len : v_r.length = s - j := F.length_of_mem_R (by omega) (by omega) hv_r
  let d_R' := (true, v_r) :: d_R
  have hval_R' : IsValidDecomp F d_R' :=
    isValidDecomp_cons_iff.mpr ⟨⟨s - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hv_r⟩, hval_R⟩
  have htrue_R' : ∀ q ∈ d_R', q.1 = true :=
    fun q hq ↦ (List.mem_cons.mp hq).elim (fun h ↦ h ▸ rfl) (htrue_R q)
  have hflat_R' : (d_R'.map Prod.snd).flatten = v_r ++ (d_R.map Prod.snd).flatten := by simp [d_R']
  have hlen_gt : y.length < (u_j ++ (d_R'.map Prod.snd).flatten).length := by
    rw [hflat_R', List.length_append, List.length_append, huj_len, hvr_len]; omega
  have hw_eq' : w = (d_L.map Prod.snd).flatten ++ (u_j ++ (d_R'.map Prod.snd).flatten) := by
    simp [hw_eq, hflat_R', List.append_assoc]
  exact exists_true_decomp_of_suffix_block_append hval_R' htrue_R' (by omega) hj.2
    (Finset.mem_union_left _ hu_j) (suffix_of_suffix_append_le (hw_eq' ▸ hsuf) (by omega)) hlen_gt

/-- For `1 ≤ k`, `k < n`, `n ≤ 2 * k + 1`, and `F : LRFamily α k`, `oneKCode n k F` is a
`(1, k)`-overlap-free block code of length `n`. -/
theorem isOverlapFreeCode_oneKCode (hn : n ≤ 2 * k + 1) (F : LRFamily α k) :
    IsOverlapFreeCode n 1 k (oneKCode n k F) := by
  rw [isOverlapFreeCode_iff_not_hasDirectedOverlap]
  refine ⟨fun w hw ↦ length_of_mem_oneKCode hn hw, fun t ht₁ ht₂ u hu v hv hdir ↦ ?_⟩
  rcases (hasDirectedOverlap_iff_exists_append_of_one_le ht₁).mp hdir with
    ⟨p, s₁, s₂, hp_len, rfl, rfl⟩
  obtain ⟨d₁, hval₁, hfalse₁, hflat₁⟩ :=
    exists_false_decomp_of_prefix_oneKCode hn hu (hp_len ▸ ht₂) ⟨s₁, rfl⟩
  obtain ⟨d₂, hval₂, htrue₂, hflat₂⟩ :=
    exists_true_decomp_of_suffix_oneKCode hn hv (hp_len ▸ ht₂) ⟨s₂, rfl⟩
  exact not_false_decomp_and_true_decomp (List.ne_nil_of_length_pos (by omega))
    hval₁ hfalse₁ hflat₁ hval₂ htrue₂ hflat₂

private lemma filter_terminalDecomp_of_mem_oneKTerm {F : LRFamily α k} {s j : ℕ}
    (hs : s ∈ Finset.Icc (k + 1) n) (hj : j ∈ Finset.Icc (s - k) k)
    (hn : n ≤ 2 * k + 1) {c : Composition (n - s)} {i : ℕ}
    {w : List α} (hw : w ∈ oneKTerm F s j c i) :
    ((terminalDecomp F w).filter (fun p ↦ !p.1)).map (fun p ↦ p.2.length) =
      c.blocks.take i ++ [j] ∧
    ((terminalDecomp F w).filter (fun p ↦ p.1)).map (fun p ↦ p.2.length) =
      (s - j) :: c.blocks.drop i := by
  obtain ⟨d_L, d_R, u_j, v_r, _, hfalse_L, hlen_L, hu_j, hv_r, _, htrue_R, hlen_R, _, hterm⟩ :=
    exists_canonical_decomp_of_mem_oneKTerm hs hj hn hw
  rw [Finset.mem_Icc] at hs hj
  have huj_len : u_j.length = j := F.length_of_mem_L (by omega) hj.2 hu_j
  have hvr_len : v_r.length = s - j := F.length_of_mem_R (by omega) (by omega) hv_r
  have hfL1 : d_L.filter (fun p ↦ !p.1) = d_L :=
    List.filter_eq_self.mpr (fun p hp ↦ by simp [hfalse_L p hp])
  have hfR1 : d_R.filter (fun p ↦ !p.1) = [] :=
    List.filter_eq_nil_iff.mpr (fun p hp ↦ by simp [htrue_R p hp])
  have hfL2 : d_L.filter (fun p ↦ p.1) = [] :=
    List.filter_eq_nil_iff.mpr (fun p hp ↦ by simp [hfalse_L p hp])
  have hfR2 : d_R.filter (fun p ↦ p.1) = d_R :=
    List.filter_eq_self.mpr (fun p hp ↦ by simp [htrue_R p hp])
  refine ⟨?_, ?_⟩
  · rw [hterm, List.filter_append, List.filter_append, hfL1, hfR1]; simp [huj_len, hlen_L]
  · rw [hterm, List.filter_append, List.filter_append, hfL2, hfR2]; simp [hvr_len, hlen_R]

/-- Uniqueness of parameters `(s, j, c, i)` in `oneKTerm`: if a word `w` belongs to both
`oneKTerm F s₁ j₁ c₁ i₁` and `oneKTerm F s₂ j₂ c₂ i₂`, then `s₁ = s₂`, `j₁ = j₂`,
`c₁.blocks = c₂.blocks`, and `i₁ = i₂`. -/
lemma oneKTerm_unique_params {F : LRFamily α k} {s₁ j₁ s₂ j₂ : ℕ}
    (hs₁ : s₁ ∈ Finset.Icc (k + 1) n) (hj₁ : j₁ ∈ Finset.Icc (s₁ - k) k)
    (hs₂ : s₂ ∈ Finset.Icc (k + 1) n) (hj₂ : j₂ ∈ Finset.Icc (s₂ - k) k)
    (hn : n ≤ 2 * k + 1)
    {c₁ : Composition (n - s₁)} {i₁ : ℕ} (hi₁ : i₁ ∈ Finset.Icc 0 c₁.length)
    {c₂ : Composition (n - s₂)} {i₂ : ℕ} (hi₂ : i₂ ∈ Finset.Icc 0 c₂.length)
    {w : List α} (hw₁ : w ∈ oneKTerm F s₁ j₁ c₁ i₁) (hw₂ : w ∈ oneKTerm F s₂ j₂ c₂ i₂) :
    s₁ = s₂ ∧ j₁ = j₂ ∧ c₁.blocks = c₂.blocks ∧ i₁ = i₂ := by
  have h₁ := filter_terminalDecomp_of_mem_oneKTerm hs₁ hj₁ hn hw₁
  have h₂ := filter_terminalDecomp_of_mem_oneKTerm hs₂ hj₂ hn hw₂
  have hL_inj := List.append_inj' (h₁.1.symm.trans h₂.1) rfl
  have htake_eq : c₁.blocks.take i₁ = c₂.blocks.take i₂ := hL_inj.1
  have hj_eq : j₁ = j₂ := by simpa using hL_inj.2
  have hR := h₁.2.symm.trans h₂.2
  injection hR with hsub_eq hdrop_eq
  rw [Finset.mem_Icc] at hs₁ hj₁ hs₂ hj₂ hi₁ hi₂
  have hblocks_eq : c₁.blocks = c₂.blocks := by
    rw [← List.take_append_drop i₁ c₁.blocks, ← List.take_append_drop i₂ c₂.blocks,
      htake_eq, hdrop_eq]
  have hi_eq : i₁ = i₂ := by
    rw [← List.length_take_of_le hi₁.2, htake_eq, List.length_take_of_le hi₂.2]
  exact ⟨by omega, hj_eq, hblocks_eq, hi_eq⟩

/-- Exact cardinality formula for the code `oneKCode n k F`. -/
theorem card_oneKCode (hn : n ≤ 2 * k + 1) (F : LRFamily α k) :
    (oneKCode n k F).card =
      ∑ s ∈ Finset.Icc (k + 1) n,
        ∑ j ∈ Finset.Icc (s - k) k,
          ∑ c : Composition (n - s),
            ∑ i ∈ Finset.Icc 0 c.length,
              (((c.blocks.take i).map (fun a ↦ (F.L a).card)).prod *
                (F.L j).card * (F.R (s - j)).card *
                ((c.blocks.drop i).map (fun a ↦ (F.R a).card)).prod) := by
  rw [oneKCode_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun s hs ↦ ?_)
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun c _ ↦ ?_)
        rw [Finset.card_biUnion]
        · exact Finset.sum_congr rfl (fun i _ ↦ card_oneKTerm F hs hj hn c i)
        · intro i₁ hi₁ i₂ hi₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro w hw₁ hw₂; exact hne (oneKTerm_unique_params hs hj hs hj hn hi₁ hi₂ hw₁ hw₂).2.2.2
      · intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro w hw₁ hw₂; simp only [Finset.mem_biUnion] at hw₁ hw₂
        rcases hw₁ with ⟨i₁, hi₁, hw₁⟩; rcases hw₂ with ⟨i₂, hi₂, hw₂⟩
        exact hne (Composition.ext (oneKTerm_unique_params hs hj hs hj hn hi₁ hi₂ hw₁ hw₂).2.2.1)
    · intro j₁ hj₁ j₂ hj₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro w hw₁ hw₂; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hw₁ hw₂
      rcases hw₁ with ⟨c₁, i₁, hi₁, hw₁⟩; rcases hw₂ with ⟨c₂, i₂, hi₂, hw₂⟩
      exact hne (oneKTerm_unique_params hs hj₁ hs hj₂ hn hi₁ hi₂ hw₁ hw₂).2.1
  · intro s₁ hs₁ s₂ hs₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro w hw₁ hw₂; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hw₁ hw₂
    rcases hw₁ with ⟨j₁, hj₁, c₁, i₁, hi₁, hw₁⟩; rcases hw₂ with ⟨j₂, hj₂, c₂, i₂, hi₂, hw₂⟩
    exact hne (oneKTerm_unique_params hs₁ hj₁ hs₂ hj₂ hn hi₁ hi₂ hw₁ hw₂).1

private lemma mem_wordListProd_map_L_of_false_decomp (F : LRFamily α k)
    {d : List (Bool × List α)} (hval : IsValidDecomp F d) (hfalse : ∀ p ∈ d, p.1 = false) :
    (d.map Prod.snd).flatten ∈ wordListProd ((d.map (fun p ↦ p.2.length)).map F.L) := by
  induction d with
  | nil => simp
  | cons p rest ih =>
    rw [isValidDecomp_cons_iff] at hval; have hp_false := hfalse p List.mem_cons_self
    rcases p with ⟨bp, u⟩; dsimp only at hp_false; subst hp_false
    rcases hval.1 with ⟨m, hm, hu⟩; rw [Finset.mem_Icc] at hm
    simp only [Bool.false_eq_true, ↓reduceIte] at hu
    simp only [List.map_cons, List.flatten_cons, wordListProd_cons, F.length_of_mem_L hm.1 hm.2 hu]
    exact mem_wordSetMul.mpr ⟨u, hu, (rest.map Prod.snd).flatten,
      ih hval.2 (fun q hq ↦ hfalse q (List.mem_cons_of_mem _ hq)), rfl⟩

private lemma mem_wordListProd_map_R_of_true_decomp (F : LRFamily α k)
    {d : List (Bool × List α)} (hval : IsValidDecomp F d) (htrue : ∀ p ∈ d, p.1 = true) :
    (d.map Prod.snd).flatten ∈ wordListProd ((d.map (fun p ↦ p.2.length)).map F.R) := by
  induction d with
  | nil => simp
  | cons p rest ih =>
    rw [isValidDecomp_cons_iff] at hval; have hp_true := htrue p List.mem_cons_self
    rcases p with ⟨bp, u⟩; dsimp only at hp_true; subst hp_true
    rcases hval.1 with ⟨m, hm, hu⟩; rw [Finset.mem_Icc] at hm; simp only [↓reduceIte] at hu
    simp only [List.map_cons, List.flatten_cons, wordListProd_cons, F.length_of_mem_R hm.1 hm.2 hu]
    exact mem_wordSetMul.mpr ⟨u, hu, (rest.map Prod.snd).flatten,
      ih hval.2 (fun q hq ↦ htrue q (List.mem_cons_of_mem _ hq)), rfl⟩

/-- Constructive membership criterion for `oneKCode n k F` from a left `L`-block sequence, middle
pair `u_j ∈ F.L j` and `v_r ∈ F.R (s - j)`, and right `R`-block sequence. -/
lemma mem_oneKCode_of_split_blocks {F : LRFamily α k} {s j : ℕ}
    (hs : s ∈ Finset.Icc (k + 1) n) (hj : j ∈ Finset.Icc (s - k) k)
    (blks_L blks_R : List ℕ) (hpos : ∀ {a}, a ∈ blks_L ++ blks_R → 0 < a)
    (hsum : (blks_L ++ blks_R).sum = n - s)
    {w_L u_j v_r w_R : List α} (hw_L : w_L ∈ wordListProd (blks_L.map F.L))
    (hu_j : u_j ∈ F.L j) (hv_r : v_r ∈ F.R (s - j))
    (hw_R : w_R ∈ wordListProd (blks_R.map F.R)) :
    (w_L ++ (u_j ++ v_r)) ++ w_R ∈ oneKCode n k F := by
  let c : Composition (n - s) := ⟨blks_L ++ blks_R, hpos, hsum⟩
  let i := blks_L.length
  have hi_le : i ≤ c.length := by change blks_L.length ≤ (blks_L ++ blks_R).length; simp
  have htake : c.blocks.take i = blks_L := by change (blks_L ++ blks_R).take blks_L.length = _; simp
  have hdrop : c.blocks.drop i = blks_R := by change (blks_L ++ blks_R).drop blks_L.length = _; simp
  rw [oneKCode_def]
  refine Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_biUnion.mpr ⟨j, hj,
    Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi_le⟩, ?_⟩⟩⟩⟩
  rw [oneKTerm_def, oneKBlockList_def, htake, hdrop, wordListProd_append, wordListProd_append]
  refine mem_wordSetMul.mpr ⟨w_L ++ (u_j ++ v_r),
    mem_wordSetMul.mpr ⟨w_L, hw_L, u_j ++ v_r, ?_, rfl⟩, w_R, hw_R, rfl⟩
  simp only [wordListProd_cons, wordListProd_nil, wordSetMul_singleton_nil]
  exact mem_wordSetMul.mpr ⟨u_j, hu_j, v_r, hv_r, rfl⟩

/-- If `w` has length `n` (`k < n ≤ 2 * k + 1`) and `terminalDecomp F w` starts with a
`false`-tagged block and ends with a `true`-tagged block, then `w ∈ oneKCode n k F`. -/
lemma mem_oneKCode_of_terminalDecomp_head_false_getLast_true {F : LRFamily α k}
    (hk : 1 ≤ k) (hn : n ≤ 2 * k + 1) {w : List α} (hw_len : w.length = n)
    (hd : terminalDecomp F w ≠ [])
    (hhead : ((terminalDecomp F w).head hd).1 = false)
    (hlast : ((terminalDecomp F w).getLast hd).1 = true) :
    w ∈ oneKCode n k F := by
  let d := terminalDecomp F w
  have hval : IsValidDecomp F d := isValidDecomp_terminalDecomp F hk w
  have hnm : NoMergeDecomp k d :=
    (decompStep_eq_self_iff_noMergeDecomp F d).mp (decompStep_terminalDecomp F w)
  have hflat : (d.map Prod.snd).flatten = w := flatten_terminalDecomp F w
  obtain ⟨d_L, d_R, u_j, v_r, hdL_false, hs_gt, hnm_R, hd_decomp⟩ :=
    exists_false_true_split_of_head_false_getLast_true hnm hd hhead hlast
  have hlen_decomp : w.length = ((d_L.map Prod.snd).flatten).length +
      (u_j.length + (v_r.length + ((d_R.map Prod.snd).flatten).length)) := by
    rw [← hflat, hd_decomp]
    simp only [List.map_append, List.flatten_append, List.length_append, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    omega
  have hdR_true : ∀ p ∈ d_R, p.1 = true := by
    intro p hp; rcases hpb : p.1; swap; · rfl
    exfalso; have hdR_ne : d_R ≠ [] := List.ne_nil_of_mem hp
    have hlast_R : (d_R.getLast hdR_ne).1 = true := by
      have hget : ((d_L ++ [(false, u_j), (true, v_r)]) ++ d_R).getLast (hd_decomp ▸ hd) =
          d_R.getLast hdR_ne := List.getLast_append_of_ne_nil _ hdR_ne
      rw [← show d.getLast hd = d_R.getLast hdR_ne by simpa [hd_decomp] using hget]; exact hlast
    have := le_length_flatten_of_noMergeDecomp_of_exists_false_of_getLast_true
      hnm_R hdR_ne hlast_R ⟨p, hp, hpb⟩
    omega
  have hdL_val : IsValidDecomp F d_L :=
    fun p hp ↦ hval p (hd_decomp ▸ List.mem_append_left _ (List.mem_append_left _ hp))
  have hdR_val : IsValidDecomp F d_R :=
    fun p hp ↦ hval p (hd_decomp ▸ List.mem_append_right _ hp)
  rcases hval (false, u_j)
      (hd_decomp ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) with
    ⟨j, hj, huj_L⟩
  rcases hval (true, v_r) (hd_decomp ▸ List.mem_append_left _
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))) with
    ⟨r_len, hr_len, hvr_R⟩
  rw [Finset.mem_Icc] at hj hr_len
  simp only [Bool.false_eq_true, ↓reduceIte] at huj_L; simp only [↓reduceIte] at hvr_R
  have huj_len : u_j.length = j := F.length_of_mem_L hj.1 hj.2 huj_L
  have hvr_len : v_r.length = r_len := F.length_of_mem_R hr_len.1 hr_len.2 hvr_R
  have hblks_pos : ∀ {a}, a ∈ d_L.map (fun p ↦ p.2.length) ++ d_R.map (fun p ↦ p.2.length) →
      0 < a := by
    intro a ha; simp only [List.mem_append, List.mem_map] at ha
    rcases ha with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have := (hdL_val.length_pos hp).1; omega
    · have := (hdR_val.length_pos hp).1; omega
  have hblks_sum :
      (d_L.map (fun p ↦ p.2.length) ++ d_R.map (fun p ↦ p.2.length)).sum = n - (j + r_len) := by
    simp only [List.sum_append, sum_map_length_eq_length_flatten]; omega
  have hmem := mem_oneKCode_of_split_blocks (n := n) (s := j + r_len) (j := j)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, hj.2⟩)
    (d_L.map (fun p ↦ p.2.length)) (d_R.map (fun p ↦ p.2.length)) hblks_pos hblks_sum
    (mem_wordListProd_map_L_of_false_decomp F hdL_val hdL_false) huj_L
    (Nat.add_sub_cancel_left j r_len ▸ hvr_R)
    (mem_wordListProd_map_R_of_true_decomp F hdR_val hdR_true)
  rwa [← hflat, hd_decomp, List.map_append, List.flatten_append, List.map_append,
    List.flatten_append, List.map_cons, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_cons, List.flatten_nil, List.append_nil]

/-- If `w` has length `n` (`0 < n ≤ 2 * k + 1`), no block in `F.R i` (`1 ≤ i ≤ k`) is a prefix of
`w`, and no block in `F.L i` (`1 ≤ i ≤ k`) is a suffix of `w`, then `w ∈ oneKCode n k F`. -/
lemma mem_oneKCode_of_no_R_prefix_of_no_L_suffix {F : LRFamily α k}
    (hn_pos : 0 < n) (hk : 1 ≤ k) (hn : n ≤ 2 * k + 1) {w : List α} (hw_len : w.length = n)
    (hno_R : ∀ i ∈ Finset.Icc 1 k, ∀ x ∈ F.R i, x <+: w → False)
    (hno_L : ∀ i ∈ Finset.Icc 1 k, ∀ x ∈ F.L i, x <:+ w → False) :
    w ∈ oneKCode n k F := by
  let d := terminalDecomp F w
  have hval : IsValidDecomp F d := isValidDecomp_terminalDecomp F hk w
  have hflat : (d.map Prod.snd).flatten = w := flatten_terminalDecomp F w
  have hd : d ≠ [] := by
    rintro hnil; rw [hnil] at hflat; simp only [List.map_nil, List.flatten_nil] at hflat
    rw [← hflat, List.length_nil] at hw_len; omega
  have hhead : (d.head hd).1 = false := by
    rcases h : (d.head hd).1; · rfl
    rcases hval (d.head hd) (List.head_mem hd) with ⟨i, hi, hR⟩; simp only [h, ↓reduceIte] at hR
    exact False.elim (hno_R i hi (d.head hd).2 hR (hflat ▸ head_snd_prefix_flatten hd))
  have hlast : (d.getLast hd).1 = true := by
    rcases h : (d.getLast hd).1; swap; · rfl
    rcases hval (d.getLast hd) (List.getLast_mem hd) with ⟨i, hi, hL⟩
    simp only [h, Bool.false_eq_true, ↓reduceIte] at hL
    exact False.elim (hno_L i hi (d.getLast hd).2 hL (hflat ▸ getLast_snd_suffix_flatten hd))
  exact mem_oneKCode_of_terminalDecomp_head_false_getLast_true hk hn hw_len hd hhead hlast

end OneKCode

end Papers.arxiv_2411_02899
