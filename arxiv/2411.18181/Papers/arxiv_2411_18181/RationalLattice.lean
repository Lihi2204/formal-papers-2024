module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Semenov, S. F. Soprunov, "On a
   lattice of relational spaces (reducts) for the order of integers", arXiv:2411.18181,
   https://arxiv.org/abs/2411.18181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18181.RationalDegreeFour

import Mathlib.GroupTheory.Perm.Fin

/-!
# Closed Supergroups of `autOrder ℚ` (`Proposition 2 / q-sen`)

Formalizes the inductive step (`patternSubgroup_succ_eq_top`) and main classification theorem
`proposition2_q_sen` (`main.tex:274-280`) from Semenov and Soprunov (*On a lattice of relational
spaces (reducts) for the order of integers*, `arXiv:2411.18181`): every subgroup of `Equiv.Perm ℚ`
containing `autOrder ℚ` and closed in `IsPointwiseClosed` is one of `⊤`, `autS ℚ`, `autB ℚ`,
`autC ℚ`, or `autOrder ℚ`. Built on `RationalSeparation` and `RationalDegreeFour`.

## Main declarations

- `patternSubgroup_succ_eq_top`: inductive step (`n ≥ 4`) via gap pigeonhole and adjacent
  transpositions.
- `proposition2_q_sen`: the 5-group classification theorem for `(ℚ, <)`.

## Source correspondence

- `main.tex:274-280`: Proposition 2 (`q-sen`), classification of closed supergroups of `Γ(ℚ, <)`.

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2411_18181

open Set

/-! ### 1. Inductive Step (`n ≥ 4`) Helpers and Gap Reduction -/

section InductiveStepAndMain

private lemma eq_top_of_adj_swaps {n : ℕ} {H : Subgroup (Equiv.Perm (Fin (n + 1)))}
    (hsw : ∀ i : Fin n, Equiv.swap i.castSucc i.succ ∈ H) :
    H = ⊤ := by
  refine eq_top_iff.mpr fun π _ ↦ ?_
  have hsub : Submonoid.closure (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) ≤
      H.toSubmonoid := by
    rw [Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hsw i
  rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hsub
  exact hsub (Submonoid.mem_top π)

private lemma rankPerm_neg_rev_succAbove_mem {G : Subgroup (Equiv.Perm ℚ)}
    (hO : autOrder ℚ ≤ G) {n : ℕ} {a : Fin (n + 2) → ℚ} (ha : StrictMono a)
    {g : Equiv.Perm ℚ} (hg : g ∈ G) {z : Fin (n + 2) → ℚ} (hz : Function.Injective z)
    (hz_def : ∀ m : Fin (n + 2), z m = -g (a (Fin.revPerm m))) (u : Fin (n + 2)) :
    rankPerm (z ∘ u.succAbove) (hz.comp u.succAbove_right_injective) ∈
      (patternSubgroup G (n + 1)).map
        (MulAut.conj (Fin.revPerm : Equiv.Perm (Fin (n + 1)))).toMonoidHom := by
  have hcomp : z ∘ u.succAbove =
      fun m ↦ -(g ∘ a ∘ (Fin.revPerm u).succAbove) (Fin.revPerm m) := by
    ext m; dsimp; rw [hz_def, Fin.revPerm_apply, Fin.rev_succAbove]; rfl
  have hf' : Function.Injective
      (fun m ↦ -(g ∘ a ∘ (Fin.revPerm u).succAbove) (Fin.revPerm m)) := by
    simpa only [← hcomp] using hz.comp u.succAbove_right_injective
  have h1 := rankPerm_neg_rev
    (g.injective.comp (ha.injective.comp (Fin.revPerm u).succAbove_right_injective)) hf'
  have hrm : rankPerm (z ∘ u.succAbove) (hz.comp u.succAbove_right_injective) =
      Fin.revPerm * rankPerm (g ∘ a ∘ (Fin.revPerm u).succAbove)
        (g.injective.comp (ha.injective.comp (Fin.revPerm u).succAbove_right_injective)) *
      Fin.revPerm :=
    (rankPerm_eq_of_lt_iff_lt (hz.comp u.succAbove_right_injective) fun p q ↦ by
      simp only [hcomp, rankPerm_lt_iff_lt]).trans h1
  have hr2 : (Fin.revPerm : Equiv.Perm (Fin (n + 1))) * Fin.revPerm = 1 := by ext m; simp
  have hinv : (Fin.revPerm : Equiv.Perm (Fin (n + 1)))⁻¹ = Fin.revPerm :=
    inv_eq_iff_mul_eq_one.mpr hr2
  rw [hrm]
  refine ⟨_, rankPerm_mem_patternSubgroup hO
    (ha.comp (Fin.revPerm u).strictMono_succAbove) hg, ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hinv, mul_assoc]

private lemma mem_of_mem_conj_revPerm {m : ℕ} {H : Subgroup (Equiv.Perm (Fin m))}
    {x y : Equiv.Perm (Fin m)}
    (hx : x ∈ H.map (MulAut.conj (Fin.revPerm : Equiv.Perm (Fin m))).toMonoidHom)
    (hxy : (Fin.revPerm : Equiv.Perm (Fin m)) * x * Fin.revPerm = y) : y ∈ H := by
  rcases hx with ⟨z, hzH, rfl⟩
  have hr2 : (Fin.revPerm : Equiv.Perm (Fin m)) * Fin.revPerm = 1 := by ext i; simp
  have hinv : (Fin.revPerm : Equiv.Perm (Fin m))⁻¹ = Fin.revPerm :=
    inv_eq_iff_mul_eq_one.mpr hr2
  rw [← hxy]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hinv, mul_assoc]
  rw [hr2, mul_one, ← mul_assoc, hr2, one_mul]
  exact hzH

private noncomputable def gapN {n : ℕ} (bSort : Fin n → ℚ) (q : ℚ) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun r : Fin n ↦ bSort r < q).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n))⟩

private lemma lt_gapN_iff {n : ℕ} {bSort : Fin n → ℚ} (hb : StrictMono bSort)
    {q : ℚ} (hq : ∀ r : Fin n, q ≠ bSort r) (r : Fin n) :
    r.1 < (gapN bSort q).1 ↔ bSort r < q := by
  let S := Finset.univ.filter fun s : Fin n ↦ bSort s < q
  change r.1 < S.card ↔ bSort r < q
  constructor
  · intro hlt
    by_contra hnot
    have hqr : q < bSort r := lt_of_le_of_ne (not_lt.mp hnot) (hq r)
    have hsub : S.image Fin.val ⊆ Finset.range r.1 := fun m hm ↦ by
      rw [Finset.mem_image] at hm
      obtain ⟨s, hs, rfl⟩ := hm
      rw [Finset.mem_filter] at hs
      rw [Finset.mem_range]
      exact hb.lt_iff_lt.mp (hs.2.trans hqr)
    have hcard : S.card ≤ r.1 :=
      (Finset.card_image_of_injective S Fin.val_injective).symm.trans_le
        ((Finset.card_le_card hsub).trans_eq (Finset.card_range r.1))
    omega
  · intro hlt
    let L := Finset.univ.filter fun s : Fin n ↦ s.1 ≤ r.1
    have hsub : L ⊆ S := fun s hs ↦ by
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨Finset.mem_univ s, (hb.monotone hs.2).trans_lt hlt⟩
    have himg : L.image Fin.val = Finset.range (r.1 + 1) := by
      ext m
      simp only [L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨s, hs, hsm⟩ ↦ hsm ▸ Nat.lt_succ_of_le hs,
        fun hm ↦ ⟨⟨m, by omega⟩, Nat.lt_succ_iff.mp hm, rfl⟩⟩
    have hcard : r.1 + 1 ≤ S.card := by
      calc r.1 + 1 = (Finset.range (r.1 + 1)).card := (Finset.card_range _).symm
        _ = (L.image Fin.val).card := congrArg Finset.card himg.symm
        _ = L.card := Finset.card_image_of_injective L Fin.val_injective
        _ ≤ S.card := Finset.card_le_card hsub
    exact Nat.lt_of_succ_le hcard

private lemma fin_succAbove_val {m : ℕ} (u : Fin (m + 1)) (i : Fin m) :
    (u.succAbove i).1 = if i.1 < u.1 then i.1 else i.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp_all

private lemma rankPerm_succAbove_of_perm {n : ℕ} {z : Fin (n + 2) → ℚ}
    (hz : Function.Injective z) (Z : Fin (n + 2) → ℚ) (hZ : StrictMono Z)
    (π : Equiv.Perm (Fin (n + 2))) (hπ : ∀ m : Fin (n + 2), Z (π m) = z m)
    (u : Fin (n + 2)) (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : ∀ i : Fin (n + 1), ((π u).succAbove (σ i)).1 = (π (u.succAbove i)).1) :
    rankPerm (z ∘ u.succAbove) (hz.comp u.succAbove_right_injective) = σ := by
  refine rankPerm_eq_of_lt_iff_lt (hz.comp u.succAbove_right_injective) fun i j ↦ ?_
  change σ i < σ j ↔ z (u.succAbove i) < z (u.succAbove j)
  rw [← hπ, ← hπ, hZ.lt_iff_lt, ← (π u).strictMono_succAbove.lt_iff_lt]
  simp only [Fin.lt_def, hσ]

private noncomputable def dropPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 2)))
    (u : Fin (n + 2)) : Equiv.Perm (Fin (n + 1)) :=
  let f : Fin (n + 1) → Fin (n + 1) := fun i ↦
    let x := π (u.succAbove i)
    if h : x < π u then ⟨x.1, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ (π u).2)⟩
    else ⟨x.1 - 1, by
      have hne : x ≠ π u := π.injective.ne (u.succAbove_ne i)
      have hgt : (π u).1 < x.1 :=
        lt_of_le_of_ne (not_lt.mp h) (Ne.symm (Fin.ext_iff.not.mp hne))
      omega⟩
  have hinj : Function.Injective f := fun i j hij ↦ by
    have h1 : ((π u).succAbove (f i)).1 = (π (u.succAbove i)).1 := by
      rw [fin_succAbove_val]; dsimp [f]; split_ifs with h <;>
        have hne := π.injective.ne (u.succAbove_ne i) <;>
        simp only [Fin.ext_iff] at * <;> omega
    have h2 : ((π u).succAbove (f j)).1 = (π (u.succAbove j)).1 := by
      rw [fin_succAbove_val]; dsimp [f]; split_ifs with h <;>
        have hne := π.injective.ne (u.succAbove_ne j) <;>
        simp only [Fin.ext_iff] at * <;> omega
    exact u.succAbove_right_injective (π.injective (Fin.ext (h1.symm.trans
      ((congrArg (fun t : Fin (n + 1) ↦ ((π u).succAbove t).1) hij).trans h2))))
  Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj)

private lemma dropPerm_val {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (u : Fin (n + 2))
    (i : Fin (n + 1)) :
    (dropPerm π u i).1 =
      if (π (u.succAbove i)).1 < (π u).1 then (π (u.succAbove i)).1
      else (π (u.succAbove i)).1 - 1 := by
  dsimp [dropPerm]
  by_cases h : π (u.succAbove i) < π u
  · rw [dite_eq_left h, ite_eq_left (Fin.lt_def.mp h)]
  · rw [dite_eq_right h, ite_eq_right (mt Fin.lt_def.mpr h)]

private lemma dropPerm_succAbove {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (u : Fin (n + 2))
    (i : Fin (n + 1)) :
    ((π u).succAbove (dropPerm π u i)).1 = (π (u.succAbove i)).1 := by
  rw [fin_succAbove_val, dropPerm_val]
  have hne : (π (u.succAbove i)).1 ≠ (π u).1 :=
    Fin.val_ne_of_ne (π.injective.ne (u.succAbove_ne i))
  split_ifs <;> omega

private lemma rankPerm_succAbove_dropPerm {n : ℕ} {z : Fin (n + 2) → ℚ}
    (hz : Function.Injective z) (Z : Fin (n + 2) → ℚ) (hZ : StrictMono Z)
    (π : Equiv.Perm (Fin (n + 2))) (hπ : ∀ m : Fin (n + 2), Z (π m) = z m)
    (u : Fin (n + 2)) :
    rankPerm (z ∘ u.succAbove) (hz.comp u.succAbove_right_injective) = dropPerm π u :=
  rankPerm_succAbove_of_perm hz Z hZ π hπ u (dropPerm π u) (dropPerm_succAbove π u)

private def gapZ {n k : ℕ} (hk2 : k + 2 < n) (bSort : Fin n → ℚ) (xlo xhi : ℚ)
    (r : Fin (n + 2)) : ℚ :=
  if r.1 ≤ k + 1 then bSort ⟨min r.1 (n - 1), by omega⟩
  else if r.1 = k + 2 then xlo
  else if r.1 = k + 3 then xhi
  else bSort ⟨r.1 - 2, by omega⟩

private lemma gapZ_strictMono {n k : ℕ} (hk2 : k + 2 < n) {bSort : Fin n → ℚ}
    (hbSort : StrictMono bSort) {xlo xhi : ℚ} (hx : xlo < xhi)
    (hb_xlo : bSort ⟨k + 1, by omega⟩ < xlo) (hxhi_b : xhi < bSort ⟨k + 2, by omega⟩) :
    StrictMono (gapZ hk2 bSort xlo xhi) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  dsimp [gapZ]
  change (if i.1 ≤ k + 1 then bSort ⟨min i.1 (n - 1), _⟩ else if i.1 = k + 2 then xlo
      else if i.1 = k + 3 then xhi else bSort ⟨i.1 - 2, _⟩) <
    (if i.1 + 1 ≤ k + 1 then bSort ⟨min (i.1 + 1) (n - 1), _⟩
      else if i.1 + 1 = k + 2 then xlo else if i.1 + 1 = k + 3 then xhi
      else bSort ⟨i.1 + 1 - 2, _⟩)
  rcases (by omega : i.1 ≤ k ∨ i.1 = k + 1 ∨ i.1 = k + 2 ∨ i.1 = k + 3 ∨
      k + 4 ≤ i.1) with h | h | h | h | h
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    exact hbSort (Fin.lt_def.mpr (by simp; omega))
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simpa [show min i.1 (n - 1) = k + 1 by omega] using hb_xlo
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    exact hx
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simpa [show i.1 + 1 - 2 = k + 2 by omega] using hxhi_b
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hbSort (Fin.lt_def.mpr (by simp; omega))

private def gapPiFn (n k : ℕ) (hd : Bool) (m : ℕ) : ℕ :=
  if m < k then m else if m = k then k + 1 else if m = k + 1 then k
  else if m < n then m + 2 else if m = n then (if hd then k + 2 else k + 3)
  else if hd then k + 3 else k + 2

private lemma gapPiFn_lt {n k : ℕ} {hd : Bool} {m : ℕ} (hm : m < k) :
    gapPiFn n k hd m = m := by
  dsimp [gapPiFn]; rw [ite_eq_left hm]

private lemma gapPiFn_k {n k : ℕ} {hd : Bool} {m : ℕ} (hm : m = k) :
    gapPiFn n k hd m = k + 1 := by
  dsimp [gapPiFn]; rw [ite_eq_right (by omega), ite_eq_left hm]

private lemma gapPiFn_k1 {n k : ℕ} {hd : Bool} {m : ℕ} (hm : m = k + 1) :
    gapPiFn n k hd m = k := by
  dsimp [gapPiFn]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hm]

private lemma gapPiFn_mid {n k : ℕ} {hd : Bool} {m : ℕ} (hm1 : k + 2 ≤ m) (hm2 : m < n) :
    gapPiFn n k hd m = m + 2 := by
  dsimp [gapPiFn]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hm2]

private lemma gapPiFn_n {n k : ℕ} {hd : Bool} {m : ℕ} (hk2 : k + 2 < n) (hm : m = n) :
    gapPiFn n k hd m = if hd then k + 2 else k + 3 := by
  dsimp [gapPiFn]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left hm]

private lemma gapPiFn_n1 {n k : ℕ} {hd : Bool} {m : ℕ} (hk2 : k + 2 < n) (hm : m = n + 1) :
    gapPiFn n k hd m = if hd then k + 3 else k + 2 := by
  dsimp [gapPiFn]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

private def gapPiInvFn (n k : ℕ) (hd : Bool) (r : ℕ) : ℕ :=
  if r < k then r else if r = k then k + 1 else if r = k + 1 then k
  else if r = (if hd then k + 2 else k + 3) then n
  else if r = (if hd then k + 3 else k + 2) then n + 1
  else r - 2

private noncomputable def gapPi (n k : ℕ) (hk2 : k + 2 < n) (hd : Bool) :
    Equiv.Perm (Fin (n + 2)) :=
  have hlt : ∀ m < n + 2, gapPiFn n k hd m < n + 2 := fun m hm ↦ by
    dsimp [gapPiFn]; split_ifs <;> omega
  have hlinv : ∀ m < n + 2, gapPiInvFn n k hd (gapPiFn n k hd m) = m := fun m hm ↦ by
    cases hd <;> dsimp [gapPiFn] <;> split_ifs <;> dsimp [gapPiInvFn] <;> split_ifs <;> omega
  Equiv.ofBijective (fun m : Fin (n + 2) ↦ ⟨gapPiFn n k hd m.1, hlt m.1 m.2⟩)
    ((Finite.injective_iff_bijective).mp fun i j hij ↦ Fin.ext (by
      have h : gapPiFn n k hd i.1 = gapPiFn n k hd j.1 := congrArg Fin.val hij
      rw [← hlinv i.1 i.2, ← hlinv j.1 j.2, h]))

private lemma gapPi_val (n k : ℕ) (hk2 : k + 2 < n) (hd : Bool) (m : Fin (n + 2)) :
    (gapPi n k hk2 hd m).1 = gapPiFn n k hd m.1 := rfl

private lemma dropPerm_gapPi_eq {n k : ℕ} (hk2 : k + 2 < n) (hd : Bool)
    (u : Fin (n + 2)) (f : ℕ → ℕ) (p : ℕ) (hp : gapPiFn n k hd u.1 = p)
    (hchk : ∀ i < n + 1, ∀ a,
      a = gapPiFn n k hd (if i < u.1 then i else i + 1) →
      (if a < p then a else a - 1) = f i)
    (i : Fin (n + 1)) :
    (dropPerm (gapPi n k hk2 hd) u i).1 = f i.1 := by
  rw [dropPerm_val, gapPi_val, gapPi_val, fin_succAbove_val, hp]
  exact hchk i.1 i.2 _ rfl

private def pyFn (n k i : ℕ) : ℕ :=
  if i < k then i else if i = k then k + 1 else if i = k + 1 then k
  else if i < n then i + 1 else k + 2

private lemma pyFn_lt {n k i : ℕ} (hi : i < k) : pyFn n k i = i := by
  dsimp [pyFn]; rw [ite_eq_left hi]

private lemma pyFn_k {n k i : ℕ} (hi : i = k) : pyFn n k i = k + 1 := by
  dsimp [pyFn]; rw [ite_eq_right (by omega), ite_eq_left hi]

private lemma pyFn_k1 {n k i : ℕ} (hi : i = k + 1) : pyFn n k i = k := by
  dsimp [pyFn]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]

private lemma pyFn_mid {n k i : ℕ} (hi1 : k + 2 ≤ i) (hi2 : i < n) : pyFn n k i = i + 1 := by
  dsimp [pyFn]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi2]

private lemma pyFn_n {n k i : ℕ} (hk2 : k + 2 < n) (hi : i = n) : pyFn n k i = k + 2 := by
  dsimp [pyFn]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

private lemma dropPerm_py_val (n k : ℕ) (hk2 : k + 2 < n) (hd : Bool) (i : Fin (n + 1)) :
    (dropPerm (gapPi n k hk2 hd) (Fin.castSucc (Fin.last n)) i).1 = pyFn n k i.1 := by
  have hlast : (Fin.castSucc (Fin.last n)).1 = n := rfl
  refine dropPerm_gapPi_eq hk2 hd (Fin.castSucc (Fin.last n)) (pyFn n k)
    (if hd then k + 2 else k + 3) (by rw [hlast, gapPiFn_n hk2 rfl])
    (fun j _ a ha_eq ↦ ?_) i
  rw [ha_eq, hlast]
  rcases (by omega : j < k ∨ j = k ∨ j = k + 1 ∨ (k + 2 ≤ j ∧ j < n) ∨ j = n) with
    h | h | h | ⟨h1, h2⟩ | h
  · have hif : (if j < n then j else j + 1) = j := ite_eq_left (by omega)
    rw [hif, gapPiFn_lt h, pyFn_lt h, ite_eq_left (by cases hd <;> simp <;> omega)]
  · have hif : (if j < n then j else j + 1) = j := ite_eq_left (by omega)
    rw [hif, gapPiFn_k h, pyFn_k h, ite_eq_left (by cases hd <;> simp)]
  · have hif : (if j < n then j else j + 1) = j := ite_eq_left (by omega)
    rw [hif, gapPiFn_k1 h, pyFn_k1 h, ite_eq_left (by cases hd <;> simp)]
  · have hif : (if j < n then j else j + 1) = j := ite_eq_left h2
    rw [hif, gapPiFn_mid h1 h2, pyFn_mid h1 h2, ite_eq_right (by cases hd <;> simp <;> omega)]
    omega
  · have hif : (if j < n then j else j + 1) = j + 1 := ite_eq_right (by omega)
    rw [hif, gapPiFn_n1 hk2 (by omega), pyFn_n hk2 h]
    cases hd <;> simp

private def pyInvFn (n k i : ℕ) : ℕ :=
  if i < k then i else if i = k then k + 1 else if i = k + 1 then k
  else if i = k + 2 then n else i - 1

private lemma pyInvFn_lt {n k i : ℕ} (hi : i < k) : pyInvFn n k i = i := by
  dsimp [pyInvFn]; rw [ite_eq_left hi]

private lemma pyInvFn_k {n k i : ℕ} (hi : i = k) : pyInvFn n k i = k + 1 := by
  dsimp [pyInvFn]; rw [ite_eq_right (by omega), ite_eq_left hi]

private lemma pyInvFn_k1 {n k i : ℕ} (hi : i = k + 1) : pyInvFn n k i = k := by
  dsimp [pyInvFn]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]

private lemma pyInvFn_k2 {n k i : ℕ} (hi : i = k + 2) : pyInvFn n k i = n := by
  dsimp [pyInvFn]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]

private lemma pyInvFn_gt {n k i : ℕ} (hi : k + 3 ≤ i) : pyInvFn n k i = i - 1 := by
  dsimp [pyInvFn]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

private lemma dropPerm_py_inv_val (n k : ℕ) (hk2 : k + 2 < n) (hd : Bool) (i : Fin (n + 1)) :
    ((dropPerm (gapPi n k hk2 hd) (Fin.castSucc (Fin.last n)))⁻¹ i).1 =
      pyInvFn n k i.1 := by
  let j : Fin (n + 1) := ⟨pyInvFn n k i.1, by dsimp [pyInvFn]; split_ifs <;> omega⟩
  have hj : dropPerm (gapPi n k hk2 hd) (Fin.castSucc (Fin.last n)) j = i := by
    ext; rw [dropPerm_py_val]; dsimp [j, pyInvFn, pyFn]; split_ifs <;> omega
  exact congrArg Fin.val (Equiv.Perm.inv_eq_iff_eq.mpr hj.symm)

private lemma fin_swap_val {m a b : ℕ} (ha : a < m) (hb : b < m) (x : Fin m) :
    (Equiv.swap (⟨a, ha⟩ : Fin m) ⟨b, hb⟩ x).1 =
      if x.1 = a then b else if x.1 = b then a else x.1 := by
  rw [Equiv.swap_apply_def]
  by_cases h1 : x.1 = a
  · rw [ite_eq_left (Fin.ext h1), ite_eq_left h1]
  · rw [ite_eq_right (Fin.ext_iff.not.mpr h1), ite_eq_right h1]
    by_cases h2 : x.1 = b
    · rw [ite_eq_left (Fin.ext h2), ite_eq_left h2]
    · rw [ite_eq_right (Fin.ext_iff.not.mpr h2), ite_eq_right h2]

private def gapA (n k : ℕ) (hk3 : k + 3 < n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap ⟨k + 2, by omega⟩ ⟨k + 3, by omega⟩ *
    Equiv.swap ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ *
    Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩

private def gapT (n k : ℕ) (hk3 : k + 3 < n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap ⟨k + 2, by omega⟩ ⟨n, by omega⟩ *
    Equiv.swap ⟨k + 3, by omega⟩ ⟨n, by omega⟩

private lemma gapA_val (n k : ℕ) (hk3 : k + 3 < n) (i : Fin (n + 1)) :
    (gapA n k hk3 i).1 =
      if i.1 = k then k + 3 else if i.1 = k + 1 then k
      else if i.1 = k + 2 then k + 1 else if i.1 = k + 3 then k + 2 else i.1 := by
  have eval : ∀ {v₀ v₁ v₂ v₃ : ℕ}, i.1 = v₀ →
      (if v₀ = k then k + 1 else if v₀ = k + 1 then k else v₀) = v₁ →
      (if v₁ = k + 1 then k + 2 else if v₁ = k + 2 then k + 1 else v₁) = v₂ →
      (if v₂ = k + 2 then k + 3 else if v₂ = k + 3 then k + 2 else v₂) = v₃ →
      (gapA n k hk3 i).1 = v₃ := by
    intro v₀ v₁ v₂ v₃ h₀ h₁ h₂ h₃
    have s1 : (Equiv.swap (⟨k, by omega⟩ : Fin (n + 1)) ⟨k + 1, by omega⟩ i).1 = v₁ := by
      rw [fin_swap_val, h₀, h₁]
    have s2 : (Equiv.swap (⟨k + 1, by omega⟩ : Fin (n + 1)) ⟨k + 2, by omega⟩
        (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩ i)).1 = v₂ := by
      rw [fin_swap_val, s1, h₂]
    change (Equiv.swap (⟨k + 2, by omega⟩ : Fin (n + 1)) ⟨k + 3, by omega⟩ _).1 = v₃
    rw [fin_swap_val, s2, h₃]
  rcases (by omega : i.1 = k ∨ i.1 = k + 1 ∨ i.1 = k + 2 ∨ i.1 = k + 3 ∨
      (i.1 ≠ k ∧ i.1 ≠ k + 1 ∧ i.1 ≠ k + 2 ∧ i.1 ≠ k + 3)) with
    h | h | h | h | ⟨h1, h2, h3, h4⟩
  · rw [@eval k (k + 1) (k + 2) (k + 3) h (by simp) (by simp) (by simp), ite_eq_left h]
  · rw [@eval (k + 1) k k k h (by simp) (by simp) (by simp),
      ite_eq_right (by omega), ite_eq_left h]
  · rw [@eval (k + 2) (k + 2) (k + 1) (k + 1) h (by simp) (by simp) (by simp),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
  · rw [@eval (k + 3) (k + 3) (k + 3) (k + 2) h (by simp) (by simp) (by simp),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
  · rw [@eval i.1 i.1 i.1 i.1 rfl
        (by rw [ite_eq_right h1, ite_eq_right h2])
        (by rw [ite_eq_right h2, ite_eq_right h3])
        (by rw [ite_eq_right h3, ite_eq_right h4]),
      ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

private lemma gapA_inv_val (n k : ℕ) (hk3 : k + 3 < n) (i : Fin (n + 1)) :
    ((gapA n k hk3)⁻¹ i).1 =
      if i.1 = k + 3 then k else if i.1 = k then k + 1
      else if i.1 = k + 1 then k + 2 else if i.1 = k + 2 then k + 3 else i.1 := by
  let j : Fin (n + 1) :=
    ⟨if i.1 = k + 3 then k else if i.1 = k then k + 1
     else if i.1 = k + 1 then k + 2 else if i.1 = k + 2 then k + 3 else i.1,
     by split_ifs <;> omega⟩
  have hij : gapA n k hk3 j = i := by
    ext; rw [gapA_val]; dsimp [j]; split_ifs <;> omega
  exact congrArg Fin.val (Equiv.Perm.inv_eq_iff_eq.mpr hij.symm)

private lemma gapT_val (n k : ℕ) (hk3 : k + 3 < n) (i : Fin (n + 1)) :
    (gapT n k hk3 i).1 =
      if i.1 = k + 2 then n else if i.1 = k + 3 then k + 2
      else if i.1 = n then k + 3 else i.1 := by
  have eval : ∀ {v₀ v₁ v₂ : ℕ}, i.1 = v₀ →
      (if v₀ = k + 3 then n else if v₀ = n then k + 3 else v₀) = v₁ →
      (if v₁ = k + 2 then n else if v₁ = n then k + 2 else v₁) = v₂ →
      (gapT n k hk3 i).1 = v₂ := by
    intro v₀ v₁ v₂ h₀ h₁ h₂
    have s1 : (Equiv.swap (⟨k + 3, by omega⟩ : Fin (n + 1)) ⟨n, by omega⟩ i).1 = v₁ := by
      rw [fin_swap_val, h₀, h₁]
    change (Equiv.swap (⟨k + 2, by omega⟩ : Fin (n + 1)) ⟨n, by omega⟩ _).1 = v₂
    rw [fin_swap_val, s1, h₂]
  rcases (by omega : i.1 = k + 2 ∨ i.1 = k + 3 ∨ i.1 = n ∨
      (i.1 ≠ k + 2 ∧ i.1 ≠ k + 3 ∧ i.1 ≠ n)) with h | h | h | ⟨h1, h2, h3⟩
  · rw [@eval (k + 2) (k + 2) n h
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
        (by rw [ite_eq_left rfl]),
      ite_eq_left h]
  · rw [@eval (k + 3) n (k + 2) h
        (by rw [ite_eq_left rfl])
        (by rw [ite_eq_right (by omega), ite_eq_left rfl]),
      ite_eq_right (by omega), ite_eq_left h]
  · rw [@eval n (k + 3) (k + 3) h
        (by rw [ite_eq_right (by omega), ite_eq_left rfl])
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
  · rw [@eval i.1 i.1 i.1 rfl
        (by rw [ite_eq_right h2, ite_eq_right h3])
        (by rw [ite_eq_right h1, ite_eq_right h3]),
      ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

private lemma gapT_inv_val (n k : ℕ) (hk3 : k + 3 < n) (i : Fin (n + 1)) :
    ((gapT n k hk3)⁻¹ i).1 =
      if i.1 = n then k + 2 else if i.1 = k + 2 then k + 3
      else if i.1 = k + 3 then n else i.1 := by
  let j : Fin (n + 1) :=
    ⟨if i.1 = n then k + 2 else if i.1 = k + 2 then k + 3
     else if i.1 = k + 3 then n else i.1, by split_ifs <;> omega⟩
  have hij : gapT n k hk3 j = i := by
    ext; rw [gapT_val]; dsimp [j]; split_ifs <;> omega
  exact congrArg Fin.val (Equiv.Perm.inv_eq_iff_eq.mpr hij.symm)

private lemma gapA_T_word (n k : ℕ) (hk3 : k + 3 < n) :
    gapA n k hk3 * (gapT n k hk3)⁻¹ * (gapA n k hk3)⁻¹ * (gapT n k hk3)⁻¹ * gapA n k hk3 =
      Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
  ext i
  simp only [Equiv.Perm.mul_apply]
  have eval : ∀ {v₁ v₂ v₃ v₄ v₅ v₆ : ℕ}, i.1 = v₁ →
      (if v₁ = k then k + 3 else if v₁ = k + 1 then k
        else if v₁ = k + 2 then k + 1 else if v₁ = k + 3 then k + 2 else v₁) = v₂ →
      (if v₂ = n then k + 2 else if v₂ = k + 2 then k + 3
        else if v₂ = k + 3 then n else v₂) = v₃ →
      (if v₃ = k + 3 then k else if v₃ = k then k + 1
        else if v₃ = k + 1 then k + 2 else if v₃ = k + 2 then k + 3 else v₃) = v₄ →
      (if v₄ = n then k + 2 else if v₄ = k + 2 then k + 3
        else if v₄ = k + 3 then n else v₄) = v₅ →
      (if v₅ = k then k + 3 else if v₅ = k + 1 then k
        else if v₅ = k + 2 then k + 1 else if v₅ = k + 3 then k + 2 else v₅) = v₆ →
      (gapA n k hk3 ((gapT n k hk3)⁻¹ ((gapA n k hk3)⁻¹
        ((gapT n k hk3)⁻¹ (gapA n k hk3 i))))).1 = v₆ := by
    intro v₁ v₂ v₃ v₄ v₅ v₆ h₁ h₂ h₃ h₄ h₅ h₆
    have s1 : (gapA n k hk3 i).1 = v₂ := by rw [gapA_val, h₁, h₂]
    have s2 : ((gapT n k hk3)⁻¹ (gapA n k hk3 i)).1 = v₃ := by rw [gapT_inv_val, s1, h₃]
    have s3 : ((gapA n k hk3)⁻¹ ((gapT n k hk3)⁻¹ (gapA n k hk3 i))).1 = v₄ := by
      rw [gapA_inv_val, s2, h₄]
    have s4 : ((gapT n k hk3)⁻¹
        ((gapA n k hk3)⁻¹ ((gapT n k hk3)⁻¹ (gapA n k hk3 i)))).1 = v₅ := by
      rw [gapT_inv_val, s3, h₅]
    rw [gapA_val, s4, h₆]
  rcases (by omega : i.1 = k ∨ i.1 = k + 1 ∨ i.1 = k + 2 ∨ i.1 = k + 3 ∨ i.1 = n ∨
      (i.1 ≠ k ∧ i.1 ≠ k + 1 ∧ i.1 ≠ k + 2 ∧ i.1 ≠ k + 3 ∧ i.1 ≠ n)) with
    h | h | h | h | h | ⟨h1, h2, h3, h4, h5⟩
  · rw [@eval k (k + 3) n n (k + 2) (k + 1) h (by simp)
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl])
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)])
        (by rw [ite_eq_left rfl]) (by simp),
      fin_swap_val, ite_eq_left h]
  · rw [@eval (k + 1) k k (k + 1) (k + 1) k h (by simp)
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
        (by simp)
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
        (by simp),
      fin_swap_val, ite_eq_right (by omega), ite_eq_left h]
  · rw [@eval (k + 2) (k + 1) (k + 1) (k + 2) (k + 3) (k + 2) h (by simp)
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
        (by simp)
        (by rw [ite_eq_right (by omega), ite_eq_left rfl]) (by simp),
      fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.symm
  · rw [@eval (k + 3) (k + 2) (k + 3) k k (k + 3) h (by simp)
        (by rw [ite_eq_right (by omega), ite_eq_left rfl]) (by simp)
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
        (by simp),
      fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.symm
  · rw [@eval n n (k + 2) (k + 3) n n h
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)])
        (by rw [ite_eq_left rfl]) (by simp)
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl])
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]),
      fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.symm
  · rw [@eval i.1 i.1 i.1 i.1 i.1 i.1 rfl
        (by rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4])
        (by rw [ite_eq_right h5, ite_eq_right h3, ite_eq_right h4])
        (by rw [ite_eq_right h4, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3])
        (by rw [ite_eq_right h5, ite_eq_right h3, ite_eq_right h4])
        (by rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]),
      fin_swap_val, ite_eq_right h1, ite_eq_right h2]

private lemma adj_swap_gap_hd_true {n k : ℕ} (hk2 : k + 2 < n)
    {H : Subgroup (Equiv.Perm (Fin (n + 1)))}
    (hp_py : dropPerm (gapPi n k hk2 true) (Fin.castSucc (Fin.last n)) ∈ H)
    (hpk2 : dropPerm (gapPi n k hk2 true) ⟨k + 2, by omega⟩ ∈ H) :
    Equiv.swap (⟨k, by omega⟩ : Fin (n + 1)) ⟨k + 1, by omega⟩ ∈ H := by
  let uk2 : Fin (n + 2) := ⟨k + 2, by omega⟩
  have huk2 : uk2.1 = k + 2 := rfl
  let p_py := dropPerm (gapPi n k hk2 true) (Fin.castSucc (Fin.last n))
  let pk2 := dropPerm (gapPi n k hk2 true) uk2
  let pk2Fn : ℕ → ℕ := fun j ↦
    if j < k then j else if j = k then k + 1 else if j = k + 1 then k
    else if j < n - 1 then j + 2 else if j = n - 1 then k + 2 else k + 3
  have hpk2_val : ∀ i : Fin (n + 1), (pk2 i).1 = pk2Fn i.1 := fun i ↦ by
    refine dropPerm_gapPi_eq hk2 true uk2 pk2Fn (k + 4)
      (gapPiFn_mid le_rfl hk2) (fun j _ a ha_eq ↦ ?_) i
    rw [ha_eq, huk2]; dsimp [pk2Fn]
    rcases (by omega : j < k ∨ j = k ∨ j = k + 1 ∨
        (k + 2 ≤ j ∧ j < n - 1) ∨ j = n - 1 ∨ j = n) with h | h | h | ⟨h1, h2⟩ | h | h
    · rw [ite_eq_left (by omega : j < k + 2), gapPiFn_lt h]; split_ifs <;> omega
    · rw [ite_eq_left (by omega : j < k + 2), gapPiFn_k h]; split_ifs <;> omega
    · rw [ite_eq_left (by omega : j < k + 2), gapPiFn_k1 h]; split_ifs <;> omega
    · rw [ite_eq_right (by omega : ¬ j < k + 2),
        gapPiFn_mid (show k + 2 ≤ j + 1 by omega) (show j + 1 < n by omega)]; split_ifs <;> omega
    · rw [ite_eq_right (by omega : ¬ j < k + 2), gapPiFn_n hk2 (show j + 1 = n by omega),
        ite_eq_left rfl]; split_ifs <;> omega
    · rw [ite_eq_right (by omega : ¬ j < k + 2), gapPiFn_n1 hk2 (show j + 1 = n + 1 by omega),
        ite_eq_left rfl]; split_ifs <;> omega
  have hword : p_py * p_py = Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩ * pk2 := by
    ext i
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, dropPerm_py_val, dropPerm_py_val,
      fin_swap_val, hpk2_val i]
    rcases (by omega : i.1 < k ∨ i.1 = k ∨ i.1 = k + 1 ∨
        (k + 2 ≤ i.1 ∧ i.1 < n - 1) ∨ i.1 = n - 1 ∨ i.1 = n) with h | h | h | ⟨h1, h2⟩ | h | h
    · have hr : pk2Fn i.1 = i.1 := by dsimp [pk2Fn]; rw [ite_eq_left h]
      rw [pyFn_lt h, pyFn_lt h, hr]; split_ifs <;> omega
    · have hp1 : pyFn n k i.1 = k + 1 := pyFn_k h
      have hr : pk2Fn i.1 = k + 1 := by dsimp [pk2Fn]; split_ifs <;> omega
      rw [hp1, pyFn_k1 rfl, hr]; split_ifs <;> omega
    · have hp1 : pyFn n k i.1 = k := pyFn_k1 h
      have hr : pk2Fn i.1 = k := by dsimp [pk2Fn]; split_ifs <;> omega
      rw [hp1, pyFn_k rfl, hr]; split_ifs <;> omega
    · have hp1 : pyFn n k i.1 = i.1 + 1 := pyFn_mid h1 (by omega)
      have hr : pk2Fn i.1 = i.1 + 2 := by dsimp [pk2Fn]; split_ifs <;> omega
      rw [hp1, pyFn_mid (show k + 2 ≤ i.1 + 1 by omega) (show i.1 + 1 < n by omega), hr]
      split_ifs <;> omega
    · have hp1 : pyFn n k i.1 = n := by
        rw [pyFn_mid (show k + 2 ≤ i.1 by omega) (show i.1 < n by omega)]; omega
      have hr : pk2Fn i.1 = k + 2 := by dsimp [pk2Fn]; split_ifs <;> omega
      rw [hp1, pyFn_n hk2 rfl, hr]; split_ifs <;> omega
    · have hp1 : pyFn n k i.1 = k + 2 := pyFn_n hk2 h
      have hr : pk2Fn i.1 = k + 3 := by dsimp [pk2Fn]; split_ifs <;> omega
      rw [hp1, pyFn_mid le_rfl hk2, hr]; split_ifs <;> omega
  have hsw_eq : Equiv.swap (⟨k, by omega⟩ : Fin (n + 1)) ⟨k + 1, by omega⟩ =
      p_py * p_py * pk2⁻¹ := (mul_inv_eq_iff_eq_mul.mpr hword).symm
  rw [hsw_eq]; exact H.mul_mem (H.mul_mem hp_py hp_py) (H.inv_mem hpk2)

private lemma gapA_mem_of_dropPerm {n k : ℕ} (hk2 : k + 2 < n) (hk3 : k + 3 < n)
    {H : Subgroup (Equiv.Perm (Fin (n + 1)))}
    (hpk : dropPerm (gapPi n k hk2 false) ⟨k, by omega⟩ ∈ H)
    (hpk3 : dropPerm (gapPi n k hk2 false) ⟨k + 3, by omega⟩ ∈ H) :
    gapA n k hk3 ∈ H := by
  let uk : Fin (n + 2) := ⟨k, by omega⟩
  let uk3 : Fin (n + 2) := ⟨k + 3, by omega⟩
  have huk : uk.1 = k := rfl
  have huk3 : uk3.1 = k + 3 := rfl
  let dp := dropPerm (gapPi n k hk2 false)
  let pkFn : ℕ → ℕ := fun j ↦
    if j ≤ k then j else if j < n - 1 then j + 2 else if j = n - 1 then k + 2 else k + 1
  let pk3Fn : ℕ → ℕ := fun j ↦
    if j < k then j else if j = k then k + 1 else if j = k + 1 then k
    else if j = k + 2 then k + 4 else if j < n - 1 then j + 2
    else if j = n - 1 then k + 3 else k + 2
  have hpk_val : ∀ i : Fin (n + 1), (dp uk i).1 = pkFn i.1 := fun i ↦ by
    refine dropPerm_gapPi_eq hk2 false uk pkFn (k + 1) (gapPiFn_k rfl) (fun j _ a ha_eq ↦ ?_) i
    rw [ha_eq, huk]; dsimp [pkFn]
    rcases (by omega : j < k ∨ j = k ∨ (k + 1 ≤ j ∧ j < n - 1) ∨
        j = n - 1 ∨ j = n) with h | h | ⟨h1, h2⟩ | h | h
    · rw [ite_eq_left h, gapPiFn_lt h]; split_ifs <;> omega
    · rw [ite_eq_right (by omega : ¬ j < k), gapPiFn_k1 (show j + 1 = k + 1 by omega)]
      split_ifs <;> omega
    · rw [ite_eq_right (by omega : ¬ j < k),
        gapPiFn_mid (show k + 2 ≤ j + 1 by omega) (show j + 1 < n by omega)]; split_ifs <;> omega
    · rw [ite_eq_right (by omega : ¬ j < k), gapPiFn_n hk2 (show j + 1 = n by omega),
        ite_eq_right Bool.false_ne_true]; split_ifs <;> omega
    · rw [ite_eq_right (by omega : ¬ j < k), gapPiFn_n1 hk2 (show j + 1 = n + 1 by omega),
        ite_eq_right Bool.false_ne_true]; split_ifs <;> omega
  have hpk3_val : ∀ i : Fin (n + 1), (dp uk3 i).1 = pk3Fn i.1 := fun i ↦ by
    refine dropPerm_gapPi_eq hk2 false uk3 pk3Fn (k + 5)
      (gapPiFn_mid (by omega) hk3) (fun j _ a ha_eq ↦ ?_) i
    rw [ha_eq, huk3]; dsimp [pk3Fn]
    rcases (by omega : j < k ∨ j = k ∨ j = k + 1 ∨ j = k + 2 ∨
        (k + 3 ≤ j ∧ j < n - 1) ∨ j = n - 1 ∨ j = n) with
      h | h | h | h | ⟨h1, h2⟩ | h | h
    · rw [ite_eq_left (by omega : j < k + 3), gapPiFn_lt h]; split_ifs <;> omega
    · rw [ite_eq_left (by omega : j < k + 3), gapPiFn_k h]; split_ifs <;> omega
    · rw [ite_eq_left (by omega : j < k + 3), gapPiFn_k1 h]; split_ifs <;> omega
    · rw [ite_eq_left (by omega : j < k + 3),
        gapPiFn_mid (show k + 2 ≤ j by omega) (show j < n by omega)]; split_ifs <;> omega
    · rw [ite_eq_right (by omega : ¬ j < k + 3),
        gapPiFn_mid (show k + 2 ≤ j + 1 by omega) (show j + 1 < n by omega)]; split_ifs <;> omega
    · rw [ite_eq_right (by omega : ¬ j < k + 3), gapPiFn_n hk2 (show j + 1 = n by omega),
        ite_eq_right Bool.false_ne_true]; split_ifs <;> omega
    · rw [ite_eq_right (by omega : ¬ j < k + 3), gapPiFn_n1 hk2 (show j + 1 = n + 1 by omega),
        ite_eq_right Bool.false_ne_true]; split_ifs <;> omega
  have hmul : dp uk = gapA n k hk3 * dp uk3 := by
    ext i; rw [Equiv.Perm.mul_apply, gapA_val]
    rcases (by omega : i.1 < k ∨ i.1 = k ∨ i.1 = k + 1 ∨ i.1 = k + 2 ∨
        (k + 3 ≤ i.1 ∧ i.1 < n - 1) ∨ i.1 = n - 1 ∨ i.1 = n) with
      h | h | h | h | ⟨h1, h2⟩ | h | h
    · have hl : (dp uk i).1 = i.1 := by rw [hpk_val]; dsimp [pkFn]; split_ifs <;> omega
      have hr : (dp uk3 i).1 = i.1 := by rw [hpk3_val]; dsimp [pk3Fn]; rw [ite_eq_left h]
      rw [hl, hr]; split_ifs <;> omega
    · have hl : (dp uk i).1 = k := by rw [hpk_val]; dsimp [pkFn]; split_ifs <;> omega
      have hr : (dp uk3 i).1 = k + 1 := by rw [hpk3_val]; dsimp [pk3Fn]; split_ifs <;> omega
      rw [hl, hr]; split_ifs <;> omega
    · have hl : (dp uk i).1 = k + 3 := by rw [hpk_val]; dsimp [pkFn]; split_ifs <;> omega
      have hr : (dp uk3 i).1 = k := by rw [hpk3_val]; dsimp [pk3Fn]; split_ifs <;> omega
      rw [hl, hr]; split_ifs <;> omega
    · have hl : (dp uk i).1 = k + 4 := by rw [hpk_val]; dsimp [pkFn]; split_ifs <;> omega
      have hr : (dp uk3 i).1 = k + 4 := by rw [hpk3_val]; dsimp [pk3Fn]; split_ifs <;> omega
      rw [hl, hr]; split_ifs <;> omega
    · have hl : (dp uk i).1 = i.1 + 2 := by rw [hpk_val]; dsimp [pkFn]; split_ifs <;> omega
      have hr : (dp uk3 i).1 = i.1 + 2 := by rw [hpk3_val]; dsimp [pk3Fn]; split_ifs <;> omega
      rw [hl, hr]; split_ifs <;> omega
    · have hl : (dp uk i).1 = k + 2 := by rw [hpk_val]; dsimp [pkFn]; split_ifs <;> omega
      have hr : (dp uk3 i).1 = k + 3 := by rw [hpk3_val]; dsimp [pk3Fn]; split_ifs <;> omega
      rw [hl, hr]; split_ifs <;> omega
    · have hl : (dp uk i).1 = k + 1 := by rw [hpk_val]; dsimp [pkFn]; split_ifs <;> omega
      have hr : (dp uk3 i).1 = k + 2 := by rw [hpk3_val]; dsimp [pk3Fn]; split_ifs <;> omega
      rw [hl, hr]; split_ifs <;> omega
  have heq : gapA n k hk3 = dp uk * (dp uk3)⁻¹ := eq_mul_inv_iff_mul_eq.mpr hmul.symm
  rw [heq]; exact H.mul_mem hpk (H.inv_mem hpk3)

private lemma gapT_mem_of_dropPerm {n k : ℕ} (hk2 : k + 2 < n) (hk3 : k + 3 < n)
    {H : Subgroup (Equiv.Perm (Fin (n + 1)))}
    (hp_py : dropPerm (gapPi n k hk2 false) (Fin.castSucc (Fin.last n)) ∈ H)
    (hpn1 : dropPerm (gapPi n k hk2 false) ⟨n - 1, by omega⟩ ∈ H) :
    gapT n k hk3 ∈ H := by
  let u_py : Fin (n + 2) := Fin.castSucc (Fin.last n)
  let un1 : Fin (n + 2) := ⟨n - 1, by omega⟩
  have hun1 : un1.1 = n - 1 := rfl
  let dp := dropPerm (gapPi n k hk2 false)
  let pn1Fn : ℕ → ℕ := fun j ↦
    if j < k then j else if j = k then k + 1 else if j = k + 1 then k
    else if j < n - 1 then j + 2 else if j = n - 1 then k + 3 else k + 2
  have hpn1_val : ∀ i : Fin (n + 1), (dp un1 i).1 = pn1Fn i.1 := fun i ↦ by
    refine dropPerm_gapPi_eq hk2 false un1 pn1Fn (n + 1)
      (by rw [hun1, gapPiFn_mid (by omega) (by omega)]; omega)
      (fun j _ a ha_eq ↦ ?_) i
    rw [ha_eq, hun1]; dsimp [pn1Fn]
    rcases (by omega : j < k ∨ j = k ∨ j = k + 1 ∨
        (k + 2 ≤ j ∧ j < n - 1) ∨ j = n - 1 ∨ j = n) with
      h | h | h | ⟨h1, h2⟩ | h | h
    · rw [ite_eq_left (by omega : j < n - 1), gapPiFn_lt h]; split_ifs; omega
    · rw [ite_eq_left (by omega : j < n - 1), gapPiFn_k h]; split_ifs <;> omega
    · rw [ite_eq_left (by omega : j < n - 1), gapPiFn_k1 h]; split_ifs <;> omega
    · rw [ite_eq_left h2, gapPiFn_mid h1 (show j < n by omega)]; split_ifs <;> omega
    · rw [ite_eq_right (by omega : ¬ j < n - 1), gapPiFn_n hk2 (show j + 1 = n by omega),
        ite_eq_right Bool.false_ne_true]; split_ifs <;> omega
    · rw [ite_eq_right (by omega : ¬ j < n - 1), gapPiFn_n1 hk2 (show j + 1 = n + 1 by omega),
        ite_eq_right Bool.false_ne_true]; split_ifs <;> omega
  have hmul : dp un1 * (dp u_py)⁻¹ = gapT n k hk3 * ((dp u_py)⁻¹ * dp un1) := by
    ext i
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, gapT_val, Equiv.Perm.mul_apply]
    rcases (by omega : i.1 < k ∨ i.1 = k ∨ i.1 = k + 1 ∨ i.1 = k + 2 ∨
        (k + 3 ≤ i.1 ∧ i.1 < n - 1) ∨ i.1 = n - 1 ∨ i.1 = n) with
      h | h | h | h | ⟨h1, h2⟩ | h | h
    · have hpy1 : ((dp u_py)⁻¹ i).1 = i.1 := by rw [dropPerm_py_inv_val, pyInvFn_lt h]
      have hlhs : (dp un1 ((dp u_py)⁻¹ i)).1 = i.1 := by
        rw [hpn1_val, hpy1]; dsimp [pn1Fn]; rw [ite_eq_left h]
      have hpn1i : (dp un1 i).1 = i.1 := by rw [hpn1_val]; dsimp [pn1Fn]; rw [ite_eq_left h]
      have hpy2 : ((dp u_py)⁻¹ (dp un1 i)).1 = i.1 := by
        rw [dropPerm_py_inv_val, hpn1i, pyInvFn_lt h]
      rw [hlhs, hpy2]; split_ifs <;> omega
    · have hpy1 : ((dp u_py)⁻¹ i).1 = k + 1 := by rw [dropPerm_py_inv_val, pyInvFn_k h]
      have hlhs : (dp un1 ((dp u_py)⁻¹ i)).1 = k := by
        rw [hpn1_val, hpy1]; dsimp [pn1Fn]; split_ifs <;> omega
      have hpn1i : (dp un1 i).1 = k + 1 := by rw [hpn1_val]; dsimp [pn1Fn]; split_ifs <;> omega
      have hpy2 : ((dp u_py)⁻¹ (dp un1 i)).1 = k := by
        rw [dropPerm_py_inv_val, hpn1i, pyInvFn_k1 rfl]
      rw [hlhs, hpy2]; split_ifs <;> omega
    · have hpy1 : ((dp u_py)⁻¹ i).1 = k := by rw [dropPerm_py_inv_val, pyInvFn_k1 h]
      have hlhs : (dp un1 ((dp u_py)⁻¹ i)).1 = k + 1 := by
        rw [hpn1_val, hpy1]; dsimp [pn1Fn]; split_ifs <;> omega
      have hpn1i : (dp un1 i).1 = k := by rw [hpn1_val]; dsimp [pn1Fn]; split_ifs <;> omega
      have hpy2 : ((dp u_py)⁻¹ (dp un1 i)).1 = k + 1 := by
        rw [dropPerm_py_inv_val, hpn1i, pyInvFn_k rfl]
      rw [hlhs, hpy2]; split_ifs <;> omega
    · have hpy1 : ((dp u_py)⁻¹ i).1 = n := by rw [dropPerm_py_inv_val, pyInvFn_k2 h]
      have hlhs : (dp un1 ((dp u_py)⁻¹ i)).1 = k + 2 := by
        rw [hpn1_val, hpy1]; dsimp [pn1Fn]; split_ifs <;> omega
      have hpn1i : (dp un1 i).1 = k + 4 := by rw [hpn1_val]; dsimp [pn1Fn]; split_ifs <;> omega
      have hpy2 : ((dp u_py)⁻¹ (dp un1 i)).1 = k + 3 := by
        rw [dropPerm_py_inv_val, hpn1i, pyInvFn_gt (show k + 3 ≤ k + 4 by omega)]; omega
      rw [hlhs, hpy2]; split_ifs <;> omega
    · have hpy1 : ((dp u_py)⁻¹ i).1 = i.1 - 1 := by rw [dropPerm_py_inv_val, pyInvFn_gt h1]
      have hlhs : (dp un1 ((dp u_py)⁻¹ i)).1 = i.1 + 1 := by
        rw [hpn1_val, hpy1]; dsimp [pn1Fn]; split_ifs <;> omega
      have hpn1i : (dp un1 i).1 = i.1 + 2 := by
        rw [hpn1_val]; dsimp [pn1Fn]; split_ifs <;> omega
      have hpy2 : ((dp u_py)⁻¹ (dp un1 i)).1 = i.1 + 1 := by
        rw [dropPerm_py_inv_val, hpn1i, pyInvFn_gt (show k + 3 ≤ i.1 + 2 by omega)]; omega
      rw [hlhs, hpy2]; split_ifs <;> omega
    · have hpy1 : ((dp u_py)⁻¹ i).1 = n - 2 := by
        rw [dropPerm_py_inv_val, pyInvFn_gt (show k + 3 ≤ i.1 by omega)]; omega
      have hlhs : (dp un1 ((dp u_py)⁻¹ i)).1 = n := by
        rw [hpn1_val, hpy1]; dsimp [pn1Fn]; split_ifs <;> omega
      have hpn1i : (dp un1 i).1 = k + 3 := by
        rw [hpn1_val]; dsimp [pn1Fn]; split_ifs <;> omega
      have hpy2 : ((dp u_py)⁻¹ (dp un1 i)).1 = k + 2 := by
        rw [dropPerm_py_inv_val, hpn1i, pyInvFn_gt le_rfl]; omega
      rw [hlhs, hpy2]; split_ifs <;> omega
    · have hpy1 : ((dp u_py)⁻¹ i).1 = n - 1 := by
        rw [dropPerm_py_inv_val, pyInvFn_gt (show k + 3 ≤ i.1 by omega)]; omega
      have hlhs : (dp un1 ((dp u_py)⁻¹ i)).1 = k + 3 := by
        rw [hpn1_val, hpy1]; dsimp [pn1Fn]; split_ifs <;> omega
      have hpn1i : (dp un1 i).1 = k + 2 := by
        rw [hpn1_val]; dsimp [pn1Fn]; split_ifs <;> omega
      have hpy2 : ((dp u_py)⁻¹ (dp un1 i)).1 = n := by
        rw [dropPerm_py_inv_val, hpn1i, pyInvFn_k2 rfl]
      rw [hlhs, hpy2]; split_ifs <;> omega
  have heq : gapT n k hk3 = (dp un1 * (dp u_py)⁻¹) * ((dp u_py)⁻¹ * dp un1)⁻¹ :=
    eq_mul_inv_iff_mul_eq.mpr hmul.symm
  rw [heq]
  exact H.mul_mem (H.mul_mem hpn1 (H.inv_mem hp_py))
    (H.inv_mem (H.mul_mem (H.inv_mem hp_py) hpn1))

private lemma adj_swap_gap_hd_false_lt {n k : ℕ} (hk2 : k + 2 < n) (hk3 : k + 3 < n)
    {H : Subgroup (Equiv.Perm (Fin (n + 1)))}
    (hp_py : dropPerm (gapPi n k hk2 false) (Fin.castSucc (Fin.last n)) ∈ H)
    (hpk : dropPerm (gapPi n k hk2 false) ⟨k, by omega⟩ ∈ H)
    (hpk3 : dropPerm (gapPi n k hk2 false) ⟨k + 3, by omega⟩ ∈ H)
    (hpn1 : dropPerm (gapPi n k hk2 false) ⟨n - 1, by omega⟩ ∈ H) :
    Equiv.swap (⟨k, by omega⟩ : Fin (n + 1)) ⟨k + 1, by omega⟩ ∈ H := by
  have hA := gapA_mem_of_dropPerm hk2 hk3 hpk hpk3
  have hT := gapT_mem_of_dropPerm hk2 hk3 hp_py hpn1
  rw [← gapA_T_word n k hk3]
  exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hA (H.inv_mem hT))
    (H.inv_mem hA)) (H.inv_mem hT)) hA

private lemma adj_swap_gap_hd_false_eq {n k : ℕ} (hn4 : 4 ≤ n) (hk2 : k + 2 < n)
    (hk_eq : k + 3 = n) {H : Subgroup (Equiv.Perm (Fin (n + 1)))}
    (hp_py : dropPerm (gapPi n k hk2 false) (Fin.castSucc (Fin.last n)) ∈ H)
    (hpk : dropPerm (gapPi n k hk2 false) ⟨k, by omega⟩ ∈ H)
    (hp0 : dropPerm (gapPi n k hk2 false) ⟨0, by omega⟩ ∈ H) :
    Equiv.swap (⟨k, by omega⟩ : Fin (n + 1)) ⟨k + 1, by omega⟩ ∈ H := by
  let u_py : Fin (n + 2) := Fin.castSucc (Fin.last n)
  let uk : Fin (n + 2) := ⟨k, by omega⟩
  let u0 : Fin (n + 2) := ⟨0, by omega⟩
  have huk : uk.1 = k := rfl
  have hu0 : u0.1 = 0 := rfl
  let dp := dropPerm (gapPi n k hk2 false)
  let s_ab : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨k - 1, by omega⟩ ⟨k, by omega⟩
  let s_bc : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩
  let s_n1n : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨n - 1, by omega⟩ ⟨n, by omega⟩
  let s_n2n : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨n - 2, by omega⟩ ⟨n, by omega⟩
  have hpy_sp : dp u_py = s_bc * s_n1n := by
    ext i
    rw [dropPerm_py_val, Equiv.Perm.mul_apply, fin_swap_val]
    rcases (by omega : i.1 < k ∨ i.1 = k ∨ i.1 = k + 1 ∨ i.1 = n - 1 ∨ i.1 = n) with
      h | h | h | h | h
    · have hs2 : (s_n1n i).1 = i.1 := by
        rw [fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [pyFn_lt h, hs2, ite_eq_right (by omega), ite_eq_right (by omega)]
    · have hs2 : (s_n1n i).1 = k := by
        rw [fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h
      rw [pyFn_k h, hs2, ite_eq_left rfl]
    · have hs2 : (s_n1n i).1 = k + 1 := by
        rw [fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h
      rw [pyFn_k1 h, hs2, ite_eq_right (by omega), ite_eq_left rfl]
    · have hs2 : (s_n1n i).1 = n := by rw [fin_swap_val, ite_eq_left h]
      rw [pyFn_mid (show k + 2 ≤ i.1 by omega) (show i.1 < n by omega), hs2,
        ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · have hs2 : (s_n1n i).1 = n - 1 := by
        rw [fin_swap_val, ite_eq_right (by omega), ite_eq_left h]
      rw [pyFn_n hk2 h, hs2, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  have hpk_sp : dp uk = s_n2n := by
    ext i
    let pkFn' : ℕ → ℕ := fun j ↦ if j = n - 2 then n else if j = n then n - 2 else j
    have hd_eq := dropPerm_gapPi_eq hk2 false uk pkFn' (k + 1) (gapPiFn_k rfl)
      (fun j _ a ha_eq ↦ by
        rw [ha_eq, huk]; dsimp [pkFn']
        rcases (by omega : j < k ∨ j = k ∨ j = n - 2 ∨ j = n - 1 ∨ j = n) with
          h | h | h | h | h
        · rw [ite_eq_left h, gapPiFn_lt h]; split_ifs <;> omega
        · rw [ite_eq_right (by omega : ¬ j < k), gapPiFn_k1 (show j + 1 = k + 1 by omega)]
          split_ifs <;> omega
        · rw [ite_eq_right (by omega : ¬ j < k),
            gapPiFn_mid (show k + 2 ≤ j + 1 by omega) (show j + 1 < n by omega)]
          split_ifs <;> omega
        · rw [ite_eq_right (by omega : ¬ j < k), gapPiFn_n hk2 (show j + 1 = n by omega),
            ite_eq_right Bool.false_ne_true]; split_ifs <;> omega
        · rw [ite_eq_right (by omega : ¬ j < k), gapPiFn_n1 hk2 (show j + 1 = n + 1 by omega),
            ite_eq_right Bool.false_ne_true]; split_ifs <;> omega) i
    rw [hd_eq, fin_swap_val]
  have hp0_sp : dp u0 = s_ab * s_n2n := by
    ext i
    let p0Fn : ℕ → ℕ := fun j ↦
      if j = k - 1 then k else if j = k then k - 1
      else if j = n - 2 then n else if j = n then n - 2 else j
    have hd_eq := dropPerm_gapPi_eq hk2 false u0 p0Fn 0
      (gapPiFn_lt (by rw [hu0]; omega)) (fun j _ a ha_eq ↦ by
        rw [ha_eq, hu0, ite_eq_right (Nat.not_lt_zero j)]; dsimp [p0Fn]
        rcases (by omega : j < k - 1 ∨ j = k - 1 ∨ j = k ∨
            j = n - 2 ∨ j = n - 1 ∨ j = n) with h | h | h | h | h | h
        · rw [gapPiFn_lt (show j + 1 < k by omega)]; split_ifs <;> omega
        · rw [gapPiFn_k (show j + 1 = k by omega)]; split_ifs; omega
        · rw [gapPiFn_k1 (show j + 1 = k + 1 by omega)]; split_ifs <;> omega
        · rw [gapPiFn_mid (show k + 2 ≤ j + 1 by omega) (show j + 1 < n by omega)]
          split_ifs <;> omega
        · rw [gapPiFn_n hk2 (show j + 1 = n by omega), ite_eq_right Bool.false_ne_true]
          split_ifs <;> omega
        · rw [gapPiFn_n1 hk2 (show j + 1 = n + 1 by omega),
            ite_eq_right Bool.false_ne_true]; split_ifs <;> omega) i
    rw [hd_eq, Equiv.Perm.mul_apply, fin_swap_val]; dsimp [p0Fn]
    rcases (by omega : i.1 < k - 1 ∨ i.1 = k - 1 ∨ i.1 = k ∨
        i.1 = n - 2 ∨ i.1 = n - 1 ∨ i.1 = n) with h | h | h | h | h | h
    · have hs2 : (s_n2n i).1 = i.1 := by
        rw [fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hs2]; split_ifs <;> omega
    · have hs2 : (s_n2n i).1 = k - 1 := by
        rw [fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h
      rw [hs2]; split_ifs <;> omega
    · have hs2 : (s_n2n i).1 = k := by
        rw [fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h
      rw [hs2]; split_ifs <;> omega
    · have hs2 : (s_n2n i).1 = n := by rw [fin_swap_val, ite_eq_left h]
      rw [hs2]; split_ifs <;> omega
    · have hs2 : (s_n2n i).1 = n - 1 := by
        rw [fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h
      rw [hs2]; split_ifs <;> omega
    · have hs2 : (s_n2n i).1 = n - 2 := by
        rw [fin_swap_val, ite_eq_right (by omega), ite_eq_left h]
      rw [hs2]; split_ifs <;> omega
  have hword :
      (dp u0 * dp uk * dp u_py) * (dp u0 * dp uk * dp u_py) * (dp u0 * dp uk) = s_bc := by
    have hp0k : dp u0 * dp uk = s_ab := by
      rw [hp0_sp, hpk_sp, mul_assoc, Equiv.swap_mul_self, mul_one]
    rw [hp0k, hpy_sp]
    let T := s_ab * (s_bc * s_n1n)
    have evalT : ∀ {x : Fin (n + 1)} (v₀ v₁ v₂ v₃ : ℕ), x.1 = v₀ →
        (if v₀ = n - 1 then n else if v₀ = n then n - 1 else v₀) = v₁ →
        (if v₁ = k then k + 1 else if v₁ = k + 1 then k else v₁) = v₂ →
        (if v₂ = k - 1 then k else if v₂ = k then k - 1 else v₂) = v₃ → (T x).1 = v₃ := by
      intro x v₀ v₁ v₂ v₃ h0 h1 h2 h3
      have s1 : (s_n1n x).1 = v₁ := by rw [fin_swap_val, h0, h1]
      have s2 : (s_bc (s_n1n x)).1 = v₂ := by rw [fin_swap_val, s1, h2]
      dsimp [T]; rw [fin_swap_val, s2, h3]
    have hT_lt : ∀ {x : Fin (n + 1)}, x.1 < k - 1 → (T x).1 = x.1 := fun {x} h ↦
      evalT x.1 x.1 x.1 x.1 rfl
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    have hT_km1 : ∀ {x : Fin (n + 1)}, x.1 = k - 1 → (T x).1 = k := fun h ↦
      evalT (k - 1) (k - 1) (k - 1) k h
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]) (by rw [ite_eq_left rfl])
    have hT_k : ∀ {x : Fin (n + 1)}, x.1 = k → (T x).1 = k + 1 := fun h ↦
      evalT k k (k + 1) (k + 1) h
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]) (by rw [ite_eq_left rfl])
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    have hT_kp1 : ∀ {x : Fin (n + 1)}, x.1 = k + 1 → (T x).1 = k - 1 := fun h ↦
      evalT (k + 1) (k + 1) k (k - 1) h
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
        (by rw [ite_eq_right (by omega), ite_eq_left rfl])
        (by rw [ite_eq_right (by omega), ite_eq_left rfl])
    have hT_nm1 : ∀ {x : Fin (n + 1)}, x.1 = n - 1 → (T x).1 = n := fun h ↦
      evalT (n - 1) n n n h (by rw [ite_eq_left rfl])
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    have hT_n : ∀ {x : Fin (n + 1)}, x.1 = n → (T x).1 = n - 1 := fun h ↦
      evalT n (n - 1) (n - 1) (n - 1) h (by rw [ite_eq_right (by omega), ite_eq_left rfl])
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    change T * T * s_ab = s_bc
    ext i; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rcases (by omega : i.1 < k - 1 ∨ i.1 = k - 1 ∨ i.1 = k ∨
        i.1 = k + 1 ∨ i.1 = n - 1 ∨ i.1 = n) with h | h | h | h | h | h
    · have a1 : (s_ab i).1 = i.1 := by
        rw [fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]
      have a2 : (T (s_ab i)).1 = i.1 := by rw [hT_lt (a1.symm ▸ h), a1]
      rw [hT_lt (a2.symm ▸ h), a2, fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]
    · have a1 : (s_ab i).1 = k := by rw [fin_swap_val, ite_eq_left h]
      rw [hT_kp1 (hT_k a1), fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact h.symm
    · have a1 : (s_ab i).1 = k - 1 := by
        rw [fin_swap_val, ite_eq_right (by omega), ite_eq_left h]
      rw [hT_k (hT_km1 a1), fin_swap_val, ite_eq_left h]
    · have a1 : (s_ab i).1 = k + 1 := by
        rw [fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h
      rw [hT_km1 (hT_kp1 a1), fin_swap_val, ite_eq_right (by omega), ite_eq_left h]
    · have a1 : (s_ab i).1 = n - 1 := by
        rw [fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h
      rw [hT_n (hT_nm1 a1), fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact h.symm
    · have a1 : (s_ab i).1 = n := by
        rw [fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h
      rw [hT_nm1 (hT_n a1), fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact h.symm
  change s_bc ∈ H; rw [← hword]
  exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hp0 hpk) hp_py)
    (H.mul_mem (H.mul_mem hp0 hpk) hp_py)) (H.mul_mem hp0 hpk)

private lemma adj_swap_of_gap_above {n : ℕ} (hn4 : 4 ≤ n) {k : ℕ} (hk2 : k + 2 < n)
    {H : Subgroup (Equiv.Perm (Fin (n + 1)))} {z : Fin (n + 2) → ℚ} (hz : Function.Injective z)
    (hb_sw : ∀ i j : Fin n,
      Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ i <
        Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ j ↔
      z i.castSucc.castSucc < z j.castSucc.castSucc)
    (hv : gapN (fun r : Fin n ↦
        z (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ r).castSucc.castSucc)
        (z (Fin.castSucc (Fin.last n))) =
      gapN (fun r : Fin n ↦
        z (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ r).castSucc.castSucc)
        (z (Fin.last (n + 1))))
    (hH : ∀ u : Fin (n + 2),
      rankPerm (z ∘ u.succAbove) (hz.comp u.succAbove_right_injective) ∈ H) :
    Equiv.swap (⟨k, by omega⟩ : Fin (n + 1)) ⟨k + 1, by omega⟩ ∈ H := by
  let k₀ : Fin n := ⟨k, by omega⟩
  let k₁ : Fin n := ⟨k + 1, by omega⟩
  let bSort : Fin n → ℚ := fun r ↦ z (Equiv.swap k₀ k₁ r).castSucc.castSucc
  have hbSort_sm : StrictMono bSort := fun r s hrs ↦ by
    dsimp [bSort]; rw [← hb_sw]; simpa [k₀, k₁] using hrs
  let gx : ℚ := z (Fin.castSucc (Fin.last n))
  let gy : ℚ := z (Fin.last (n + 1))
  have hv' : gapN bSort gx = gapN bSort gy := hv
  have hgx_ne : ∀ r : Fin n, gx ≠ bSort r := fun r heq ↦ by
    have h := hz heq; have hlt := (Equiv.swap k₀ k₁ r).isLt
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at h; omega
  have hgy_ne : ∀ r : Fin n, gy ≠ bSort r := fun r heq ↦ by
    have h := hz heq; have hlt := (Equiv.swap k₀ k₁ r).isLt
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at h; omega
  let v := gapN bSort gx
  have hv_lt : ∀ r : Fin n, r.1 < v.1 → bSort r < gx ∧ bSort r < gy := fun r hr ↦ by
    have hr' : r.1 < (gapN bSort gy).1 := by simpa [v, hv'] using hr
    exact ⟨(lt_gapN_iff hbSort_sm hgx_ne r).mp hr, (lt_gapN_iff hbSort_sm hgy_ne r).mp hr'⟩
  have hv_ge : ∀ r : Fin n, v.1 ≤ r.1 → gx < bSort r ∧ gy < bSort r := fun r hr ↦ by
    have h1 : ¬ bSort r < gx := by rw [← lt_gapN_iff hbSort_sm hgx_ne r]; omega
    have h2 : ¬ bSort r < gy := by
      have : ¬ r.1 < (gapN bSort gy).1 := by rw [← hv']; exact not_lt.mpr hr
      rwa [lt_gapN_iff hbSort_sm hgy_ne r] at this
    exact ⟨lt_of_le_of_ne (not_lt.mp h1) (hgx_ne r),
      lt_of_le_of_ne (not_lt.mp h2) (hgy_ne r)⟩
  have hb_at : ∀ r : Fin n, z r.castSucc.castSucc = bSort (Equiv.swap k₀ k₁ r) := fun r ↦ by
    simp [bSort]
  have hz_lt_k : ∀ {m : ℕ} (hm : m < k), z ⟨m, by omega⟩ = bSort ⟨m, by omega⟩ :=
    fun {m} hm ↦ by
      have hne1 : (⟨m, by omega⟩ : Fin n) ≠ k₀ := Fin.ext_iff.not.mpr (by simp [k₀]; omega)
      have hne2 : (⟨m, by omega⟩ : Fin n) ≠ k₁ := Fin.ext_iff.not.mpr (by simp [k₁]; omega)
      change z (⟨m, by omega⟩ : Fin n).castSucc.castSucc = _
      rw [hb_at ⟨m, by omega⟩, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hz_k : z ⟨k, by omega⟩ = bSort ⟨k + 1, by omega⟩ := by
    simpa [k₀, k₁] using hb_at k₀
  have hz_k1 : z ⟨k + 1, by omega⟩ = bSort ⟨k, by omega⟩ := by
    simpa [k₀, k₁] using hb_at k₁
  have hz_ge_k2 : ∀ {m : ℕ} (hm1 : k + 2 ≤ m) (hm2 : m < n),
      z ⟨m, by omega⟩ = bSort ⟨m, hm2⟩ := fun {m} hm1 hm2 ↦ by
    have hne1 : (⟨m, hm2⟩ : Fin n) ≠ k₀ := Fin.ext_iff.not.mpr (by simp [k₀]; omega)
    have hne2 : (⟨m, hm2⟩ : Fin n) ≠ k₁ := Fin.ext_iff.not.mpr (by simp [k₁]; omega)
    change z (⟨m, hm2⟩ : Fin n).castSucc.castSucc = _
    rw [hb_at ⟨m, hm2⟩, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  let u_py : Fin (n + 2) := Fin.castSucc (Fin.last n)
  let p_py := rankPerm (z ∘ u_py.succAbove) (hz.comp u_py.succAbove_right_injective)
  have hp_py : p_py ∈ H := hH u_py
  by_cases hv_top : v.1 = n
  · have hgy_gt : ∀ r : Fin n, bSort r < gy := fun r ↦ (hv_lt r (hv_top.symm ▸ r.2)).2
    let S_top : Fin (n + 1) → ℚ := fun r ↦
      if r.1 < n then bSort ⟨min r.1 (n - 1), by omega⟩ else gy
    have hS_top : StrictMono S_top := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      dsimp [S_top]
      rw [ite_eq_left i.2]
      by_cases hi : i.1 + 1 < n
      · rw [ite_eq_left hi]
        exact hbSort_sm (Fin.lt_def.mpr (by simp; omega))
      · rw [ite_eq_right hi]
        exact hgy_gt _
    have hpy_eq : p_py = Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
      refine rankPerm_eq_of_lt_iff_lt (hz.comp u_py.succAbove_right_injective) fun i j ↦ ?_
      let swk : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩
      have hmap : ∀ r : Fin (n + 1), S_top (swk r) = z (u_py.succAbove r) := fun r ↦ by
        have hur : (u_py.succAbove r).1 = if r.1 < n then r.1 else n + 1 := by
          rw [fin_succAbove_val]; simp [u_py]; split_ifs <;> omega
        have hS_lt : ∀ {q : Fin (n + 1)} (hq : q.1 < n),
            S_top q = bSort ⟨q.1, hq⟩ := fun {q} hq ↦ by
          dsimp [S_top]; rw [ite_eq_left hq]
          congr 1; ext; exact Nat.min_eq_left (Nat.le_pred_of_lt hq)
        have hS_n : ∀ {q : Fin (n + 1)} (hq : q.1 = n), S_top q = gy := fun {q} hq ↦ by
          dsimp [S_top]; rw [ite_eq_right (by omega)]
        rcases (by omega : r.1 < k ∨ r.1 = k ∨ r.1 = k + 1 ∨
            (k + 2 ≤ r.1 ∧ r.1 < n) ∨ r.1 = n) with h | h | h | ⟨h1, h2⟩ | h
        · have hsw : (swk r).1 = r.1 := by
            dsimp [swk]; rw [fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]
          have hu : u_py.succAbove r = ⟨r.1, by omega⟩ :=
            Fin.ext (by rw [hur, ite_eq_left (by omega)])
          rw [hS_lt (by omega), hu, hz_lt_k h]
          congr 1; exact Fin.ext hsw
        · have hsw : (swk r).1 = k + 1 := by
            dsimp [swk]; rw [fin_swap_val, ite_eq_left h]
          have hu : u_py.succAbove r = ⟨k, by omega⟩ :=
            Fin.ext (by rw [hur, ite_eq_left (by omega), h])
          rw [hS_lt (by omega), hu, hz_k]
          congr 1; exact Fin.ext hsw
        · have hsw : (swk r).1 = k := by
            dsimp [swk]; rw [fin_swap_val, ite_eq_right (by omega), ite_eq_left h]
          have hu : u_py.succAbove r = ⟨k + 1, by omega⟩ :=
            Fin.ext (by rw [hur, ite_eq_left (by omega), h])
          rw [hS_lt (by omega), hu, hz_k1]
          congr 1; exact Fin.ext hsw
        · have hsw : (swk r).1 = r.1 := by
            dsimp [swk]; rw [fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega)]
          have hu : u_py.succAbove r = ⟨r.1, by omega⟩ :=
            Fin.ext (by rw [hur, ite_eq_left h2])
          rw [hS_lt (by omega), hu, hz_ge_k2 h1 h2]
          congr 1; exact Fin.ext hsw
        · have hsw : (swk r).1 = n := by
            dsimp [swk]; rw [fin_swap_val, ite_eq_right (by omega), ite_eq_right (by omega), h]
          have hu : u_py.succAbove r = Fin.last (n + 1) :=
            Fin.ext (by rw [hur, ite_eq_right (by omega), Fin.val_last])
          rw [hS_n hsw, hu]
      change swk i < swk j ↔ z (u_py.succAbove i) < z (u_py.succAbove j)
      rw [← hmap i, ← hmap j, hS_top.lt_iff_lt]
    exact hpy_eq ▸ hp_py
  · by_cases hv_ne : v.1 ≠ k + 2
    · let uk : Fin (n + 2) := ⟨k, by omega⟩
      let uk2 : Fin (n + 2) := ⟨k + 2, by omega⟩
      let pk := rankPerm (z ∘ uk.succAbove) (hz.comp uk.succAbove_right_injective)
      let pk2 := rankPerm (z ∘ uk2.succAbove) (hz.comp uk2.succAbove_right_injective)
      let swk : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩
      have hidx_eq : ∀ i : Fin (n + 1), i ≠ ⟨k, by omega⟩ →
          uk.succAbove (swk i) = uk2.succAbove i := fun i hi ↦ by
        ext; rw [fin_succAbove_val, fin_succAbove_val]
        have hik : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
        by_cases hik1 : i.1 = k + 1
        · have hswi : swk i = ⟨k, by omega⟩ := by
            ext; dsimp [swk]; rw [fin_swap_val, ite_eq_right (by omega), ite_eq_left hik1]
          rw [hswi]; dsimp [uk, uk2]; split_ifs <;> omega
        · have hswi : swk i = i := Equiv.swap_apply_of_ne_of_ne
            (Fin.ext_iff.not.mpr hik) (Fin.ext_iff.not.mpr hik1)
          rw [hswi]; dsimp [uk, uk2]; split_ifs <;> omega
      have hidx_k_lhs : uk.succAbove (swk ⟨k, by omega⟩) = ⟨k + 2, by omega⟩ := by
        ext; rw [fin_succAbove_val]
        have hswl : (swk ⟨k, by omega⟩).1 = k + 1 := by simp [swk]
        rw [hswl]; dsimp [uk]; split_ifs <;> omega
      have hidx_k_rhs : uk2.succAbove ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
        ext; rw [fin_succAbove_val]; dsimp [uk2]; split_ifs <;> omega
      have hcomp : ∀ w : Fin (n + 1), w ≠ ⟨k, by omega⟩ →
          (bSort ⟨k + 2, by omega⟩ < z (uk2.succAbove w) ↔
            bSort ⟨k + 1, by omega⟩ < z (uk2.succAbove w)) ∧
          (z (uk2.succAbove w) < bSort ⟨k + 2, by omega⟩ ↔
            z (uk2.succAbove w) < bSort ⟨k + 1, by omega⟩) := by
        intro w hw
        have hwnk : w.1 ≠ k := fun h ↦ hw (Fin.ext h)
        by_cases hwn : w.1 < n - 1
        · let m : ℕ := if w.1 < k + 2 then w.1 else w.1 + 1
          have hm_lt : m < n := by dsimp [m]; split_ifs <;> omega
          have hw_val : uk2.succAbove w = (⟨m, hm_lt⟩ : Fin n).castSucc.castSucc := by
            ext; rw [fin_succAbove_val]; rfl
          rw [hw_val, hb_at ⟨m, hm_lt⟩]
          let r : Fin n := Equiv.swap k₀ k₁ ⟨m, hm_lt⟩
          have hr_ne : r.1 ≠ k + 1 ∧ r.1 ≠ k + 2 := by
            dsimp [r, k₀, k₁]; rw [fin_swap_val]
            dsimp [m] at *; split_ifs <;> omega
          rw [hbSort_sm.lt_iff_lt, hbSort_sm.lt_iff_lt, hbSort_sm.lt_iff_lt, hbSort_sm.lt_iff_lt]
          simp only [Fin.lt_def]; omega
        · have hw_or : uk2.succAbove w = Fin.castSucc (Fin.last n) ∨
              uk2.succAbove w = Fin.last (n + 1) := by
            rcases (by omega : w.1 = n - 1 ∨ w.1 = n) with h | h
            · left; ext; rw [fin_succAbove_val]; dsimp [uk2]; split_ifs <;> omega
            · right; ext; rw [fin_succAbove_val]; dsimp [uk2]; split_ifs <;> omega
          have hcmp : ∀ q : ℚ, q = gx ∨ q = gy →
              (bSort ⟨k + 2, by omega⟩ < q ↔ bSort ⟨k + 1, by omega⟩ < q) ∧
              (q < bSort ⟨k + 2, by omega⟩ ↔ q < bSort ⟨k + 1, by omega⟩) := fun q hq ↦ by
            rcases le_or_gt v.1 (k + 1) with hvle | hvgt
            · have hq1 : q < bSort ⟨k + 1, by omega⟩ := by
                rcases hq with rfl | rfl
                · exact (hv_ge ⟨k + 1, by omega⟩ hvle).1
                · exact (hv_ge ⟨k + 1, by omega⟩ hvle).2
              have hq2 : q < bSort ⟨k + 2, by omega⟩ :=
                hq1.trans (hbSort_sm (by simp [Fin.lt_def]))
              exact ⟨iff_of_false hq2.asymm hq1.asymm, iff_of_true hq2 hq1⟩
            · have hq2 : bSort ⟨k + 2, by omega⟩ < q := by
                rcases hq with rfl | rfl
                · exact (hv_lt ⟨k + 2, by omega⟩ (by simp; omega)).1
                · exact (hv_lt ⟨k + 2, by omega⟩ (by simp; omega)).2
              have hq1 : bSort ⟨k + 1, by omega⟩ < q :=
                (hbSort_sm (by simp [Fin.lt_def])).trans hq2
              exact ⟨iff_of_true hq2 hq1, iff_of_false hq2.asymm hq1.asymm⟩
          rcases hw_or with h | h <;> rw [h]
          · exact hcmp gx (Or.inl rfl)
          · exact hcmp gy (Or.inr rfl)
      have hmul : pk * swk = pk2 := by
        refine (rankPerm_eq_of_lt_iff_lt (hz.comp uk2.succAbove_right_injective)
          fun i j ↦ ?_).symm
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, rankPerm_lt_iff_lt]
        change z (uk.succAbove (swk i)) < z (uk.succAbove (swk j)) ↔
          z (uk2.succAbove i) < z (uk2.succAbove j)
        by_cases hi : i = ⟨k, by omega⟩ <;> by_cases hj : j = ⟨k, by omega⟩
        · subst hi hj; simp
        · subst hi
          rw [hidx_k_lhs, hidx_k_rhs, hidx_eq j hj, hz_ge_k2 le_rfl (by omega), hz_k]
          exact (hcomp j hj).1
        · subst hj
          rw [hidx_eq i hi, hidx_k_lhs, hidx_k_rhs, hz_ge_k2 le_rfl (by omega), hz_k]
          exact (hcomp i hi).2
        · rw [hidx_eq i hi, hidx_eq j hj]
      have hsw_eq : pk⁻¹ * pk2 = swk := by rw [← hmul, inv_mul_cancel_left]
      change swk ∈ H; rw [← hsw_eq]; exact H.mul_mem (H.inv_mem (hH uk)) (hH uk2)
    · have hv_eq : v.1 = k + 2 := not_ne_iff.mp hv_ne
      have hgx_ne_gy : gx ≠ gy := fun h ↦ by
        have := hz h; simp [Fin.ext_iff] at this
      let xlo : ℚ := min gx gy
      let xhi : ℚ := max gx gy
      have hxlo_hi : xlo < xhi := by
        rcases lt_or_gt_of_ne hgx_ne_gy with h | h <;> simp [xlo, xhi, h.le, h]
      have hb_xlo : bSort ⟨k + 1, by omega⟩ < xlo :=
        lt_min (hv_lt ⟨k + 1, by omega⟩ (by simp; omega)).1
          (hv_lt ⟨k + 1, by omega⟩ (by simp; omega)).2
      have hxhi_b : xhi < bSort ⟨k + 2, by omega⟩ :=
        max_lt (hv_ge ⟨k + 2, by omega⟩ (by simp; omega)).1
          (hv_ge ⟨k + 2, by omega⟩ (by simp; omega)).2
      let Z := gapZ hk2 bSort xlo xhi
      have hZ : StrictMono Z := gapZ_strictMono hk2 hbSort_sm hxlo_hi hb_xlo hxhi_b
      let hd_b : Bool := decide (gx < gy)
      let π := gapPi n k hk2 hd_b
      have hZ_le : ∀ {r : Fin (n + 2)} (hr : r.1 ≤ k + 1),
          Z r = bSort ⟨r.1, by omega⟩ := fun {r} hr ↦ by
        dsimp [Z, gapZ]; rw [ite_eq_left hr]
        congr 1; ext; exact Nat.min_eq_left (by omega)
      have hZ_k2 : ∀ {r : Fin (n + 2)} (hr : r.1 = k + 2), Z r = xlo := fun {r} hr ↦ by
        dsimp [Z, gapZ]; rw [ite_eq_right (by omega), ite_eq_left hr]
      have hZ_k3 : ∀ {r : Fin (n + 2)} (hr : r.1 = k + 3), Z r = xhi := fun {r} hr ↦ by
        dsimp [Z, gapZ]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr]
      have hZ_gt : ∀ {r : Fin (n + 2)} (hr : k + 4 ≤ r.1),
          Z r = bSort ⟨r.1 - 2, by omega⟩ := fun {r} hr ↦ by
        dsimp [Z, gapZ]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hπ : ∀ m : Fin (n + 2), Z (π m) = z m := fun m ↦ by
        rcases (by omega : m.1 < k ∨ m.1 = k ∨ m.1 = k + 1 ∨
            (k + 2 ≤ m.1 ∧ m.1 < n) ∨ m.1 = n ∨ m.1 = n + 1) with
          h | h | h | ⟨h1, h2⟩ | h | h
        · have hpm : (π m).1 = m.1 := by dsimp [π]; rw [gapPi_val, gapPiFn_lt h]
          calc Z (π m) = bSort ⟨(π m).1, by omega⟩ := hZ_le (by omega)
            _ = bSort ⟨m.1, by omega⟩ := congrArg bSort (Fin.ext hpm)
            _ = z ⟨m.1, by omega⟩ := (hz_lt_k h).symm
            _ = z m := congrArg z (Fin.ext rfl)
        · have hpm : (π m).1 = k + 1 := by dsimp [π]; rw [gapPi_val, gapPiFn_k h]
          calc Z (π m) = bSort ⟨(π m).1, by omega⟩ := hZ_le (by omega)
            _ = bSort ⟨k + 1, by omega⟩ := congrArg bSort (Fin.ext hpm)
            _ = z ⟨k, by omega⟩ := hz_k.symm
            _ = z m := congrArg z (Fin.ext h.symm)
        · have hpm : (π m).1 = k := by dsimp [π]; rw [gapPi_val, gapPiFn_k1 h]
          calc Z (π m) = bSort ⟨(π m).1, by omega⟩ := hZ_le (by omega)
            _ = bSort ⟨k, by omega⟩ := congrArg bSort (Fin.ext hpm)
            _ = z ⟨k + 1, by omega⟩ := hz_k1.symm
            _ = z m := congrArg z (Fin.ext h.symm)
        · have hpm : (π m).1 = m.1 + 2 := by dsimp [π]; rw [gapPi_val, gapPiFn_mid h1 h2]
          calc Z (π m) = bSort ⟨(π m).1 - 2, by omega⟩ := hZ_gt (by omega)
            _ = bSort ⟨m.1, h2⟩ := congrArg bSort (Fin.ext (show (π m).1 - 2 = m.1 by omega))
            _ = z ⟨m.1, by omega⟩ := (hz_ge_k2 h1 h2).symm
            _ = z m := congrArg z (Fin.ext rfl)
        · rw [show m = Fin.castSucc (Fin.last n) from Fin.ext (by simp [h])]
          change _ = gx
          by_cases hlt : gx < gy
          · have hdb : hd_b = true := decide_eq_true hlt
            have hpm : (π (Fin.castSucc (Fin.last n))).1 = k + 2 := by
              dsimp [π]; rw [gapPi_val, gapPiFn_n hk2 (by simp), hdb]; rfl
            rw [hZ_k2 hpm]; exact min_eq_left hlt.le
          · have hgt : gy < gx := lt_of_le_of_ne (not_lt.mp hlt) hgx_ne_gy.symm
            have hdb : hd_b = false := decide_eq_false hlt
            have hpm : (π (Fin.castSucc (Fin.last n))).1 = k + 3 := by
              dsimp [π]; rw [gapPi_val, gapPiFn_n hk2 (by simp), hdb]; rfl
            rw [hZ_k3 hpm]; exact max_eq_left hgt.le
        · rw [show m = Fin.last (n + 1) from Fin.ext (by simp [h])]
          change _ = gy
          by_cases hlt : gx < gy
          · have hdb : hd_b = true := decide_eq_true hlt
            have hpm : (π (Fin.last (n + 1))).1 = k + 3 := by
              dsimp [π]; rw [gapPi_val, gapPiFn_n1 hk2 (by simp), hdb]; rfl
            rw [hZ_k3 hpm]; exact max_eq_right hlt.le
          · have hgt : gy < gx := lt_of_le_of_ne (not_lt.mp hlt) hgx_ne_gy.symm
            have hdb : hd_b = false := decide_eq_false hlt
            have hpm : (π (Fin.last (n + 1))).1 = k + 2 := by
              dsimp [π]; rw [gapPi_val, gapPiFn_n1 hk2 (by simp), hdb]; rfl
            rw [hZ_k2 hpm]; exact min_eq_right hgt.le
      have hσ_py : p_py = dropPerm π u_py := rankPerm_succAbove_dropPerm hz Z hZ π hπ u_py
      by_cases hd : gx < gy
      · have hdb : hd_b = true := decide_eq_true hd
        have hπt : π = gapPi n k hk2 true := by dsimp [π]; rw [hdb]
        let uk2 : Fin (n + 2) := ⟨k + 2, by omega⟩
        have hpy' : dropPerm (gapPi n k hk2 true) u_py ∈ H := by
          rw [← hπt, ← hσ_py]; exact hp_py
        have hpk2' : dropPerm (gapPi n k hk2 true) uk2 ∈ H := by
          rw [← hπt, ← rankPerm_succAbove_dropPerm hz Z hZ π hπ uk2]; exact hH uk2
        exact adj_swap_gap_hd_true hk2 hpy' hpk2'
      · have hdb : hd_b = false := decide_eq_false hd
        have hπf : π = gapPi n k hk2 false := by dsimp [π]; rw [hdb]
        have hdp_mem : ∀ u : Fin (n + 2), dropPerm (gapPi n k hk2 false) u ∈ H := fun u ↦ by
          rw [← hπf, ← rankPerm_succAbove_dropPerm hz Z hZ π hπ u]; exact hH u
        by_cases hk3 : k + 3 < n
        · exact adj_swap_gap_hd_false_lt hk2 hk3
            (hdp_mem u_py) (hdp_mem ⟨k, by omega⟩) (hdp_mem ⟨k + 3, by omega⟩)
            (hdp_mem ⟨n - 1, by omega⟩)
        · exact adj_swap_gap_hd_false_eq hn4 hk2 (by omega)
            (hdp_mem u_py) (hdp_mem ⟨k, by omega⟩) (hdp_mem ⟨0, by omega⟩)

private lemma patternSubgroup_succ_above {G : Subgroup (Equiv.Perm ℚ)} (hO : autOrder ℚ ≤ G)
    {n : ℕ} (hn4 : 4 ≤ n) (hn : patternSubgroup G n = ⊤) (k : ℕ) (hk2 : k + 2 < n) :
    Equiv.swap (⟨k, by omega⟩ : Fin (n + 1)) ⟨k + 1, by omega⟩ ∈
      patternSubgroup G (n + 1) := by
  let k₀ : Fin n := ⟨k, by omega⟩
  let k₁ : Fin n := ⟨k + 1, by omega⟩
  have hsw : Equiv.swap k₀ k₁ ∈ patternSubgroup G n := hn ▸ Subgroup.mem_top _
  let base : Fin n → ℚ := fun r ↦ (r : ℚ)
  have hbase : StrictMono base := fun r s hrs ↦ Nat.cast_lt.mpr hrs
  obtain ⟨g, hg, hord⟩ := (mem_patternSubgroup_iff.mp hsw) base hbase
  let bSort : Fin n → ℚ := fun r ↦ g (Equiv.swap k₀ k₁ r : ℚ)
  let f : Fin (n + 2) → Fin (n + 1) := fun i ↦ gapN bSort (g ((n : ℚ) + (i : ℚ)))
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hij_lt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm)
  let x : ℚ := (n : ℚ) + (i : ℚ)
  let y : ℚ := (n : ℚ) + (j : ℚ)
  let a : Fin (n + 2) → ℚ := fun m ↦
    if m.1 < n then (m.1 : ℚ) else if m.1 = n then x else y
  have ha : StrictMono a := Fin.strictMono_iff_lt_succ.mpr fun p ↦ by
    dsimp [a]
    change (if p.1 < n then (p.1 : ℚ) else if p.1 = n then x else y) <
      if p.1 + 1 < n then ((p.1 + 1 : ℕ) : ℚ) else if p.1 + 1 = n then x else y
    by_cases hp1 : p.1 + 1 < n
    · rw [ite_eq_left (by omega), ite_eq_left hp1]; exact Nat.cast_lt.mpr (by omega)
    · by_cases hpn : p.1 + 1 = n
      · have hp_lt : p.1 < n := by omega
        have hi0 : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i.1
        rw [ite_eq_left hp_lt, ite_eq_right (by omega), ite_eq_left hpn]
        have : (p.1 : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hp_lt
        dsimp [x]; linarith
      · have hp_eq : p.1 = n := by omega
        rw [ite_eq_right (by omega), ite_eq_left hp_eq, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        dsimp [x, y]
        linarith [Nat.cast_lt (α := ℚ).mpr hij_lt]
  let z : Fin (n + 2) → ℚ := g ∘ a
  have hz : Function.Injective z := g.injective.comp ha.injective
  have hz_base : ∀ r : Fin n, z r.castSucc.castSucc = g (r : ℚ) := fun r ↦ by
    dsimp [z, a]; rw [ite_eq_left r.2]
  have hz_last1 : z (Fin.castSucc (Fin.last n)) = g x := by dsimp [z, a]; simp
  have hz_last2 : z (Fin.last (n + 1)) = g y := by dsimp [z, a]; simp
  refine adj_swap_of_gap_above hn4 hk2 hz ?_ ?_ fun u ↦ ?_
  · intro r s; rw [hz_base r, hz_base s]; exact hord r s
  · have hb_eq : (fun r : Fin n ↦
        z (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ r).castSucc.castSucc) =
        bSort := funext fun r ↦ hz_base _
    rw [hb_eq, hz_last1, hz_last2]
    exact heq
  · change rankPerm (g ∘ (a ∘ u.succAbove)) _ ∈ patternSubgroup G (n + 1)
    exact rankPerm_mem_patternSubgroup hO (ha.comp u.strictMono_succAbove) hg

private lemma patternSubgroup_succ_below {G : Subgroup (Equiv.Perm ℚ)} (hO : autOrder ℚ ≤ G)
    {n : ℕ} (hn4 : 4 ≤ n) (hn : patternSubgroup G n = ⊤) (k : ℕ) (hk2 : k + 2 < n) :
    Equiv.swap (⟨n - 1 - k, by omega⟩ : Fin (n + 1)) ⟨n - k, by omega⟩ ∈
      patternSubgroup G (n + 1) := by
  let H := patternSubgroup G (n + 1)
  let k₀ : Fin n := ⟨k, by omega⟩
  let k₁ : Fin n := ⟨k + 1, by omega⟩
  let revN : Equiv.Perm (Fin n) := Fin.revPerm
  have hsw : revN * Equiv.swap k₀ k₁ * revN ∈ patternSubgroup G n := hn ▸ Subgroup.mem_top _
  let base : Fin n → ℚ := fun r ↦ (r : ℚ)
  have hbase : StrictMono base := fun r s hrs ↦ Nat.cast_lt.mpr hrs
  obtain ⟨g, hg, hord⟩ := (mem_patternSubgroup_iff.mp hsw) base hbase
  let bSort : Fin n → ℚ := fun r ↦ -g (revN (Equiv.swap k₀ k₁ r) : ℚ)
  let f : Fin (n + 2) → Fin (n + 1) := fun i ↦ gapN bSort (-g (-(n + 2 : ℚ) + (i : ℚ)))
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hij_lt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm)
  let x : ℚ := -(n + 2 : ℚ) + (i : ℚ)
  let y : ℚ := -(n + 2 : ℚ) + (j : ℚ)
  have hxy : x < y := by dsimp [x, y]; linarith [Nat.cast_lt (α := ℚ).mpr hij_lt]
  have hy0 : y < 0 := by
    have hj : (j : ℚ) < (n : ℚ) + 2 := by exact_mod_cast j.2
    dsimp [y]; linarith
  let a : Fin (n + 2) → ℚ := fun m ↦
    if m.1 = 0 then x else if m.1 = 1 then y else ((m.1 - 2 : ℕ) : ℚ)
  have ha : StrictMono a := Fin.strictMono_iff_lt_succ.mpr fun p ↦ by
    dsimp [a]
    change (if p.1 = 0 then x else if p.1 = 1 then y else ((p.1 - 2 : ℕ) : ℚ)) <
      if p.1 + 1 = 0 then x else if p.1 + 1 = 1 then y else ((p.1 + 1 - 2 : ℕ) : ℚ)
    by_cases h0 : p.1 = 0
    · rw [ite_eq_left h0, ite_eq_right (by omega), ite_eq_left (by omega)]; exact hxy
    · by_cases h1 : p.1 = 1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact hy0.trans_le (Nat.cast_nonneg _)
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact Nat.cast_lt.mpr (by omega)
  let z : Fin (n + 2) → ℚ := fun m ↦ -g (a (Fin.revPerm m))
  have hz : Function.Injective z :=
    neg_injective.comp (g.injective.comp (ha.injective.comp Fin.revPerm.injective))
  have hz_base : ∀ r : Fin n, z r.castSucc.castSucc = -g (revN r : ℚ) := fun r ↦ by
    dsimp [z, a, revN]
    have hrev : (Fin.revPerm r.castSucc.castSucc).1 = n + 1 - r.1 := by
      simp [Fin.revPerm_apply, Fin.val_rev]
    have hrev' : (Fin.revPerm r).1 = n - 1 - r.1 := by
      simp [Fin.revPerm_apply, Fin.val_rev]; omega
    rw [hrev, ite_eq_right (by omega), ite_eq_right (by omega),
      show n + 1 - r.1 - 2 = (Fin.revPerm r).1 by omega]
  have hz_last1 : z (Fin.castSucc (Fin.last n)) = -g y := by
    dsimp [z, a]
    have hrev : (Fin.revPerm (Fin.castSucc (Fin.last n))).1 = 1 := by
      simp [Fin.revPerm_apply, Fin.val_rev]
    rw [hrev]; simp
  have hz_last2 : z (Fin.last (n + 1)) = -g x := by
    dsimp [z, a]
    have hrev : (Fin.revPerm (Fin.last (n + 1))).1 = 0 := by
      simp [Fin.revPerm_apply]
    rw [hrev]; simp
  have hmem_H' : Equiv.swap (⟨k, by omega⟩ : Fin (n + 1)) ⟨k + 1, by omega⟩ ∈
      H.map (MulAut.conj (Fin.revPerm : Equiv.Perm (Fin (n + 1)))).toMonoidHom := by
    refine adj_swap_of_gap_above hn4 hk2 hz ?_ ?_
      (rankPerm_neg_rev_succAbove_mem hO ha hg hz fun _ ↦ rfl)
    · intro r s
      rw [hz_base r, hz_base s, neg_lt_neg_iff, ← hord]
      have hrev_idem : ∀ q : Fin n, revN (revN q) = q := fun q ↦ by simp [revN]
      simp only [Equiv.Perm.mul_apply, hrev_idem]
      simp only [revN, Fin.revPerm_apply, Fin.rev_lt_rev]
      exact Iff.rfl
    · have hb_eq : (fun r : Fin n ↦
          z (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ r).castSucc.castSucc) =
          bSort := funext fun r ↦ hz_base _
      rw [hb_eq, hz_last1, hz_last2]
      exact heq.symm
  refine mem_of_mem_conj_revPerm hmem_H' ?_
  ext m
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev,
    fin_swap_val, fin_swap_val, Fin.revPerm_apply, Fin.val_rev]
  split_ifs <;> omega

/-- Inductive step: for `n ≥ 4`, if `autOrder ℚ ≤ G` and `patternSubgroup G n = ⊤`, then
`patternSubgroup G (n + 1) = ⊤`. -/
theorem patternSubgroup_succ_eq_top {G : Subgroup (Equiv.Perm ℚ)} (hO : autOrder ℚ ≤ G)
    {n : ℕ} (hn4 : 4 ≤ n) (hn : patternSubgroup G n = ⊤) :
    patternSubgroup G (n + 1) = ⊤ := by
  refine eq_top_of_adj_swaps fun i ↦ ?_
  by_cases hi : i.1 + 2 < n
  · exact patternSubgroup_succ_above hO hn4 hn i.1 hi
  · have h_below_i := patternSubgroup_succ_below hO hn4 hn (n - 1 - i.1) (by omega)
    have h1 : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin (n + 1)) = i.castSucc := by
      ext; simp; omega
    have h2 : (⟨n - (n - 1 - i.1), by omega⟩ : Fin (n + 1)) = i.succ := by
      ext; simp; omega
    rwa [h1, h2] at h_below_i

/-- Proposition 2 (`q-sen`, `main.tex:274-280`): every pointwise-closed subgroup of
`Equiv.Perm ℚ` containing `autOrder ℚ` is one of `⊤`, `autS ℚ`, `autB ℚ`, `autC ℚ`, or
`autOrder ℚ`. -/
theorem proposition2_q_sen (G : Subgroup (Equiv.Perm ℚ))
    (hG : IsPointwiseClosed G) (hO : autOrder ℚ ≤ G) :
    G = ⊤ ∨ G = autS ℚ ∨ G = autB ℚ ∨ G = autC ℚ ∨ G = autOrder ℚ := by
  by_cases hOrder : G = autOrder ℚ
  · exact Or.inr (Or.inr (Or.inr (Or.inr hOrder)))
  · by_cases hC : G ≤ autC ℚ
    · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_autC_of_le hG hO hOrder hC))))
    · by_cases hB : G ≤ autB ℚ
      · exact Or.inr (Or.inr (Or.inl (eq_autB_of_le hO hOrder hB)))
      · by_cases hS : G ≤ autS ℚ
        · exact Or.inr (Or.inl (eq_autS_of_le hG hO hS (patternSubgroup_three_eq_top hO hB hC)))
        · have h4 : patternSubgroup G 4 = ⊤ := patternSubgroup_four_eq_top_of_not_le_autS hO hS
          have hpat : ∀ k : ℕ, patternSubgroup G k = ⊤ := by
            rintro (_ | _ | _ | _ | m)
            · exact eq_top_iff.mpr fun π _ ↦ by
                have h1 : π = 1 := by ext i; exact Fin.elim0 i
                exact h1 ▸ (patternSubgroup G 0).one_mem
            · exact eq_top_iff.mpr fun π _ ↦ by
                have h1 : π = 1 := by
                  ext i; change (π i).1 = i.1; have := i.2; have := (π i).2; omega
                exact h1 ▸ (patternSubgroup G (0 + 1)).one_mem
            · exact patternSubgroup_two_eq_top_of_ne hO hOrder
            · exact patternSubgroup_three_eq_top hO hB hC
            · induction m with
              | zero => exact h4
              | succ m ih => exact patternSubgroup_succ_eq_top hO (by omega) ih
          exact Or.inl (eq_top_of_forall_patternSubgroup_eq_top hG hO hpat)

end InductiveStepAndMain

end Papers.arxiv_2411_18181
