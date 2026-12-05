/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.PathPfaffianDefs

/-!
# Exact 1-Factor Swap Parity, Acyclic Walk Surgery, and Paired Path Families

Foundational combinatorial machinery for the Section 5 two-stage block-path sign-reversing
involution (`\label{sec5}`, proof of Theorem `\label{pf2}`, lines 1033–1082) of Zong-Jun Yao and
Shi-Hao Li, *Non-intersecting path explanation for block Pfaffians and applications into
skew-orthogonal polynomials* (`arXiv:2404.00281v1`,
`stembridge_Mar29.tex`), under standard Lean axioms:

1. **Exact 1-factor vertex-swap parity**: `betweenPairCount`, `oneFactorSign_swapVertices_exact`,
   `swapVertices_eq_self_of_apply_eq`, and `prod_arcSet_swapVertices_sign`.
2. **Topological ordering and acyclic walk surgery**: `exists_topological_linearOrder`,
   `ArrowWalk.castStart`, `castWalk`, `swapWalkPrefixes`, `spliceWalk`, and `spliceWalk_involutive`.
3. **Paired path families**: `PairedPathFamily`, integer `sign`, multiplicative `weight`,
   disjointness predicates `IsUDisjoint`, `IsVDisjoint`, `IsAllDisjoint`, and `weight_eq_dual`.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

/-! ### 1. Exact Parity Identity for `Matrix.OneFactor.swapVertices` -/

section ParitySwap

/-- Number (`0`, `1`, or `2`) of partner vertices `π x`, `π y` lying strictly between `x` and `y`
in `Fin (2 * M)`. -/
def betweenPairCount {M : ℕ} (π : Matrix.OneFactor M) (x y : Fin (2 * M)) : ℕ :=
  (if x < π x ∧ π x < y then 1 else 0) + (if x < π y ∧ π y < y then 1 else 0)

theorem betweenPairCount_def {M : ℕ} (π : Matrix.OneFactor M) (x y : Fin (2 * M)) :
    betweenPairCount π x y =
      (if x < π x ∧ π x < y then 1 else 0) + (if x < π y ∧ π y < y then 1 else 0) := by rfl

private lemma stdOneFactor_div_two {M : ℕ} (i : Fin (2 * M)) :
    (Matrix.stdOneFactor M i).1 / 2 = i.1 / 2 := by
  rw [Matrix.val_stdOneFactor_apply]; split_ifs <;> omega

private def pairFlipPerm {M : ℕ} (S : Finset (Fin M)) : _root_.Equiv.Perm (Fin (2 * M)) :=
  let f : Fin (2 * M) → Fin (2 * M) := fun i ↦
    if ⟨i.1 / 2, by omega⟩ ∈ S then Matrix.stdOneFactor M i else i
  have hf : Function.Involutive f := fun i ↦ by
    dsimp only [f]; split_ifs with hi
    · have heq : (⟨(Matrix.stdOneFactor M i).1 / 2, by omega⟩ : Fin M) =
          ⟨i.1 / 2, by omega⟩ := Fin.ext (stdOneFactor_div_two i)
      have hi' : (⟨(Matrix.stdOneFactor M i).1 / 2, by omega⟩ : Fin M) ∈ S := heq ▸ hi
      simp only [hi', ↓reduceIte, Matrix.OneFactor.apply_apply]
    · rfl
  ⟨f, f, hf, hf⟩

private lemma pairFlipPerm_apply {M : ℕ} (S : Finset (Fin M)) (i : Fin (2 * M)) :
    pairFlipPerm S i = if ⟨i.1 / 2, by omega⟩ ∈ S then Matrix.stdOneFactor M i else i := rfl

private lemma pairFlipPerm_insert {M : ℕ} {S : Finset (Fin M)} {s : Fin M} (hs : s ∉ S) :
    pairFlipPerm (Insert.insert s S) =
      pairFlipPerm S * Equiv.swap ⟨2 * s.1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩ := by
  ext i; have hs_lt := s.isLt; have hi_lt := i.isLt
  let e0 : Fin (2 * M) := ⟨2 * s.1, by omega⟩
  let e1 : Fin (2 * M) := ⟨2 * s.1 + 1, by omega⟩
  change (pairFlipPerm (Insert.insert s S) i : ℕ) = (pairFlipPerm S (Equiv.swap e0 e1 i) : ℕ)
  have hd0 : (⟨e0.1 / 2, by omega⟩ : Fin M) = s := Fin.ext (by dsimp [e0]; omega)
  have hd1 : (⟨e1.1 / 2, by omega⟩ : Fin M) = s := Fin.ext (by dsimp [e1]; omega)
  by_cases his : (⟨i.1 / 2, by omega⟩ : Fin M) = s
  · have hval : i.1 / 2 = s.1 := congrArg Fin.val his
    rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
    · rw [show i = e0 from Fin.ext (by dsimp [e0]; omega), Equiv.swap_apply_left,
        pairFlipPerm_apply, pairFlipPerm_apply, hd0, hd1]; simp [e0, e1, hs]
    · rw [show i = e1 from Fin.ext (by dsimp [e1]; omega), Equiv.swap_apply_right,
        pairFlipPerm_apply, pairFlipPerm_apply, hd0, hd1]; simp [e0, e1, hs]
  · have hne0 : i ≠ e0 := fun h ↦
      his (Fin.ext (by have hv := congrArg Fin.val h; dsimp [e0] at hv ⊢; omega))
    have hne1 : i ≠ e1 := fun h ↦
      his (Fin.ext (by have hv := congrArg Fin.val h; dsimp [e1] at hv ⊢; omega))
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, pairFlipPerm_apply, pairFlipPerm_apply]; simp [his]

private lemma sign_pairFlipPerm {M : ℕ} (S : Finset (Fin M)) :
    _root_.Equiv.Perm.sign (pairFlipPerm S) = (-1 : ℤˣ) ^ S.card := by
  induction S using Finset.induction with
  | empty =>
    rw [show pairFlipPerm (∅ : Finset (Fin M)) = 1 by ext i; simp [pairFlipPerm_apply]]; simp
  | insert s S hs ih =>
    rw [pairFlipPerm_insert hs, map_mul, ih,
      _root_.Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by dsimp; omega)),
      Finset.card_insert_of_notMem hs, pow_succ]

private lemma oneFactorOfPerm_mul_pairFlipPerm {M : ℕ}
    (τ : _root_.Equiv.Perm (Fin (2 * M))) (S : Finset (Fin M)) :
    Matrix.oneFactorOfPerm (τ * pairFlipPerm S) = Matrix.oneFactorOfPerm τ := by
  have hcomm (i : Fin (2 * M)) :
      pairFlipPerm S (Matrix.stdOneFactor M (pairFlipPerm S i)) = Matrix.stdOneFactor M i := by
    let j := Matrix.stdOneFactor M (pairFlipPerm S i)
    have hj : (⟨j.1 / 2, by omega⟩ : Fin M) = ⟨i.1 / 2, by omega⟩ :=
      Fin.ext ((stdOneFactor_div_two _).trans (by
        rw [pairFlipPerm_apply]; split_ifs; exacts [stdOneFactor_div_two i, rfl]))
    rw [pairFlipPerm_apply S j, hj]; dsimp only [j]; rw [pairFlipPerm_apply S i]; split_ifs <;> simp
  have hinv : (pairFlipPerm S)⁻¹ = pairFlipPerm S :=
    inv_eq_iff_mul_eq_one.mpr (Equiv.ext (pairFlipPerm S).left_inv)
  ext k; simp [Matrix.oneFactorOfPerm_apply, mul_inv_rev, hinv, _root_.Equiv.Perm.mul_apply, hcomm]

private lemma swap_arc_flip_iff {M : ℕ} (π : Matrix.OneFactor M) {x y a b : Fin (2 * M)}
    (hxy : x < y) (hpair : π x ≠ y) (hab : a < b) (hπa : π a = b) :
    Equiv.swap x y b < Equiv.swap x y a ↔
      (a = x ∧ x < π x ∧ π x < y) ∨ (b = y ∧ x < π y ∧ π y < y) := by
  have hπb : π b = a := π.apply_eq_iff.mp hπa
  rcases eq_or_ne a x with rfl | hax
  · have hby : b ≠ y := hπa ▸ hpair
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.ne' hby]
    exact ⟨fun h ↦ Or.inl ⟨rfl, hπa ▸ hab, hπa ▸ h⟩,
      fun h ↦ h.elim (fun ⟨_, _, h2⟩ ↦ hπa ▸ h2) fun ⟨h1, _⟩ ↦ (hby h1).elim⟩
  · rcases eq_or_ne a y with rfl | hay
    · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hxy.trans hab).ne' hab.ne']
      exact ⟨fun h ↦ (lt_asymm (hxy.trans hab) h).elim, fun h ↦
        h.elim (fun ⟨h1, _⟩ ↦ (hax h1).elim) fun ⟨h1, _⟩ ↦ (hab.ne h1.symm).elim⟩
    · rcases eq_or_ne b x with rfl | hbx
      · rw [Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_left]
        exact ⟨fun h ↦ (lt_asymm (hab.trans hxy) h).elim, fun h ↦
          h.elim (fun ⟨h1, _⟩ ↦ (hax h1).elim) fun ⟨h1, _⟩ ↦ (hxy.ne h1).elim⟩
      · rcases eq_or_ne b y with rfl | hby
        · rw [Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_right]
          exact ⟨fun h ↦ Or.inr ⟨rfl, hπb ▸ h, hπb ▸ hab⟩,
            fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ (hax h1).elim) fun ⟨_, h1, _⟩ ↦ hπb ▸ h1⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_of_ne_of_ne hbx hby]
          exact ⟨fun h ↦ (lt_asymm hab h).elim, fun h ↦
            h.elim (fun ⟨h1, _⟩ ↦ (hax h1).elim) fun ⟨h1, _⟩ ↦ (hby h1).elim⟩

private lemma card_flipArcs_eq_betweenPairCount {M : ℕ} (π : Matrix.OneFactor M)
    {x y : Fin (2 * M)} (hxy : x < y) (hpair : π x ≠ y) :
    (π.arcSet.filter fun p ↦ Equiv.swap x y p.2 < Equiv.swap x y p.1).card =
      betweenPairCount π x y := by
  let A₁ := π.arcSet.filter fun p ↦ p.1 = x ∧ x < π x ∧ π x < y
  let A₂ := π.arcSet.filter fun p ↦ p.2 = y ∧ x < π y ∧ π y < y
  have hunion : (π.arcSet.filter fun p ↦ Equiv.swap x y p.2 < Equiv.swap x y p.1) = A₁ ∪ A₂ := by
    ext ⟨a, b⟩; simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp, h⟩; obtain ⟨hab, hπa⟩ := Matrix.OneFactor.mem_arcSet.mp hp
      exact ((swap_arc_flip_iff π hxy hpair hab hπa).mp h).imp (fun h1 ↦ ⟨hp, h1⟩)
        fun h2 ↦ ⟨hp, h2⟩
    · rintro (⟨hp, h1⟩ | ⟨hp, h2⟩) <;>
        exact let ⟨hab, hπa⟩ := Matrix.OneFactor.mem_arcSet.mp hp
          ⟨hp, (swap_arc_flip_iff π hxy hpair hab hπa).mpr (by tauto)⟩
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun p h₁ h₂ ↦ hpair
    ((Finset.mem_filter.mp h₂).2.1 ▸ (Finset.mem_filter.mp h₁).2.1 ▸
      (Matrix.OneFactor.mem_arcSet.mp (Finset.mem_filter.mp h₁).1).2)
  have hc1 : A₁.card = if x < π x ∧ π x < y then 1 else 0 := by
    split_ifs with hx
    · rw [show A₁ = {(x, π x)} by
        ext ⟨a, b⟩; simp only [A₁, Finset.mem_filter, Matrix.OneFactor.mem_arcSet,
          Finset.mem_singleton, Prod.ext_iff, hx, and_true]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2.symm.trans (congrArg π h3)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1.symm ▸ h2.symm ▸ hx.1, h1.symm ▸ h2.symm⟩, h1⟩⟩,
        Finset.card_singleton]
    · exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun _ h ↦
        hx (Finset.mem_filter.mp h).2.2)
  have hc2 : A₂.card = if x < π y ∧ π y < y then 1 else 0 := by
    split_ifs with hy
    · rw [show A₂ = {(π y, y)} by
        ext ⟨a, b⟩; simp only [A₂, Finset.mem_filter, Matrix.OneFactor.mem_arcSet,
          Finset.mem_singleton, Prod.ext_iff, hy, and_true]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨(π.apply_eq_iff.mp h2).symm.trans (congrArg π h3), h3⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1.symm ▸ h2.symm ▸ hy.2,
            h1.symm ▸ h2.symm ▸ π.apply_apply y⟩, h2⟩⟩, Finset.card_singleton]
    · exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun _ h ↦
        hy (Finset.mem_filter.mp h).2.2)
  rw [hunion, Finset.card_union_of_disjoint hdisj, betweenPairCount_def, hc1, hc2]

/-- **General Parity Identity for `Matrix.OneFactor.swapVertices`.** For any 1-factor `π` on
`Fin (2 * M)` and any `x < y` not paired to each other (`π x ≠ y`), conjugating `π` by
`Equiv.swap x y` multiplies `Matrix.oneFactorSign π` by `(-1) ^ (1 + betweenPairCount π x y)`. -/
theorem oneFactorSign_swapVertices_exact {M : ℕ} (π : Matrix.OneFactor M)
    {x y : Fin (2 * M)} (hxy : x < y) (hpair : π x ≠ y) :
    Matrix.oneFactorSign (π.swapVertices x y) =
      (-1 : ℤˣ) ^ (1 + betweenPairCount π x y) * Matrix.oneFactorSign π := by
  let σ := Matrix.permOfOneFactor π
  have hσ := Matrix.isPfaffianPerm_permOfOneFactor π
  have hσ_π : Matrix.oneFactorOfPerm σ = π := Matrix.oneFactorOfPerm_permOfOneFactor π
  let τ : _root_.Equiv.Perm (Fin (2 * M)) := Equiv.swap x y * σ
  let flipSet : Finset (Fin M) :=
    Finset.univ.filter fun s : Fin M ↦ τ ⟨2 * s.1 + 1, by omega⟩ < τ ⟨2 * s.1, by omega⟩
  have hcard : flipSet.card = betweenPairCount π x y := by
    rw [← card_flipArcs_eq_betweenPairCount π hxy hpair]
    refine Finset.card_bij (fun s _ ↦ (σ ⟨2 * s.1, by omega⟩, σ ⟨2 * s.1 + 1, by omega⟩))
      (fun s hs ↦ Finset.mem_filter.mpr ⟨Matrix.OneFactor.mem_arcSet.mpr
        ⟨hσ.1 s, by rw [← hσ_π]; exact Matrix.oneFactorOfPerm_apply_even σ s⟩,
        (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (by
        have hv := congrArg Fin.val (σ.injective (Prod.mk.inj heq).1); dsimp at hv; omega))
      (fun p hp ↦ ?_)
    obtain ⟨harc, hflip⟩ := Finset.mem_filter.mp hp
    obtain ⟨hab, hπa⟩ := Matrix.OneFactor.mem_arcSet.mp harc
    rcases p with ⟨a, b⟩; dsimp only at hab hπa hflip
    obtain ⟨k, hk⟩ := σ.surjective a
    let s₀ : Fin M := ⟨k.1 / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one k.1 with hm | hm
    · rw [show k = ⟨2 * s₀.1, by omega⟩ from Fin.ext (by dsimp [s₀]; omega)] at hk
      have hb : σ ⟨2 * s₀.1 + 1, by omega⟩ = b := by
        rw [← hπa, ← hk, ← hσ_π]; exact (Matrix.oneFactorOfPerm_apply_even σ s₀).symm
      exact ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [τ, hk, hb] using hflip⟩,
        Prod.ext hk hb⟩
    · rw [show k = ⟨2 * s₀.1 + 1, by omega⟩ from Fin.ext (by dsimp [s₀]; omega)] at hk
      have hb : b = σ ⟨2 * s₀.1, by omega⟩ := by
        rw [← hπa, ← hk, ← hσ_π]; exact Matrix.oneFactorOfPerm_apply_odd σ s₀
      exact (lt_asymm hab (hb ▸ hk ▸ hσ.1 s₀)).elim
  let τ' := τ * pairFlipPerm flipSet
  have hτ'_pair (s : Fin M) : τ' ⟨2 * s.1, by omega⟩ < τ' ⟨2 * s.1 + 1, by omega⟩ := by
    have hd0 : (⟨(2 * s.1) / 2, by omega⟩ : Fin M) = s := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * s.1 + 1) / 2, by omega⟩ : Fin M) = s := Fin.ext (by dsimp; omega)
    by_cases hs : s ∈ flipSet
    · simp only [τ', _root_.Equiv.Perm.mul_apply, pairFlipPerm_apply, hd0, hd1, hs, ↓reduceIte,
        Matrix.stdOneFactor_even, Matrix.stdOneFactor_odd]; exact (Finset.mem_filter.mp hs).2
    · simp only [τ', _root_.Equiv.Perm.mul_apply, pairFlipPerm_apply, hd0, hd1, hs, ↓reduceIte]
      exact lt_of_le_of_ne (not_lt.mp fun h ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        (τ.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
  have hsign := Matrix.sign_eq_oneFactorSign_of_pair_lt hτ'_pair
  rw [oneFactorOfPerm_mul_pairFlipPerm, show Matrix.oneFactorOfPerm τ = π.swapVertices x y by
    rw [Matrix.oneFactorOfPerm_swap_mul, hσ_π]] at hsign
  rw [← hsign, show τ' = Equiv.swap x y * σ * pairFlipPerm flipSet from rfl, map_mul, map_mul,
    _root_.Equiv.Perm.sign_swap hxy.ne, Matrix.sign_permOfOneFactor π, sign_pairFlipPerm, hcard,
    pow_add, pow_one]; ac_rfl

/-- Conjugating a 1-factor `π` by swapping two paired vertices `x` and `y = π x` leaves `π`
unchanged. -/
theorem swapVertices_eq_self_of_apply_eq {M : ℕ} (π : Matrix.OneFactor M)
    {x y : Fin (2 * M)} (h : π x = y) : π.swapVertices x y = π := by
  have hy : π y = x := π.apply_eq_iff.mp h
  ext i; simp only [Matrix.OneFactor.swapVertices_apply]
  by_cases hix : i = x; · subst hix; simp [h, hy]
  by_cases hiy : i = y; · subst hiy; simp [h, hy]
  rw [Equiv.swap_apply_of_ne_of_ne hix hiy]
  exact congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne
    (fun hx ↦ hiy (π.injective (hx.trans hy.symm)))
    (fun hy' ↦ hix (π.injective (hy'.trans h.symm))))

/-- Arc-product reindexing under `Matrix.OneFactor.swapVertices` tracking flipped arc signs. -/
theorem prod_arcSet_swapVertices_sign {M : ℕ} (π : Matrix.OneFactor M)
    {x y : Fin (2 * M)} (hxy : x < y) (hpair : π x ≠ y) (f f' : Fin (2 * M) × Fin (2 * M) → ℤ)
    (hmap : ∀ p ∈ π.arcSet,
      let w₁ := Equiv.swap x y p.1; let w₂ := Equiv.swap x y p.2
      f' (if w₁ < w₂ then (w₁, w₂) else (w₂, w₁)) = (if w₂ < w₁ then -1 else 1) * f p) :
    (∏ q ∈ (π.swapVertices x y).arcSet, f' q) =
      (-1 : ℤ) ^ betweenPairCount π x y * ∏ p ∈ π.arcSet, f p := by
  let sw := Equiv.swap x y
  let img (p : Fin (2 * M) × Fin (2 * M)) :=
    if sw p.1 < sw p.2 then (sw p.1, sw p.2) else (sw p.2, sw p.1)
  have himg_mem (p) (hp : p ∈ π.arcSet) : img p ∈ (π.swapVertices x y).arcSet := by
    obtain ⟨hlt, hπp⟩ := Matrix.OneFactor.mem_arcSet.mp hp; dsimp only [img]; split_ifs with hw
    · exact Matrix.OneFactor.mem_arcSet.mpr ⟨hw, by simp [sw, hπp]⟩
    · exact Matrix.OneFactor.mem_arcSet.mpr ⟨lt_of_le_of_ne (not_lt.mp hw)
        (sw.injective.ne hlt.ne).symm, by simp [sw, π.apply_eq_iff.mp hπp]⟩
  have himg_surj (q) (hq : q ∈ (π.swapVertices x y).arcSet) :
      ∃ p, ∃ _ : p ∈ π.arcSet, img p = q := by
    obtain ⟨hlt, hπq⟩ := Matrix.OneFactor.mem_arcSet.mp hq
    have hπ_sw : π (sw q.1) = sw q.2 := sw.injective (by simpa [sw] using hπq)
    by_cases h12 : sw q.1 < sw q.2
    · exact ⟨(sw q.1, sw q.2), Matrix.OneFactor.mem_arcSet.mpr ⟨h12, hπ_sw⟩, by simp [img, sw, hlt]⟩
    · exact ⟨(sw q.2, sw q.1), Matrix.OneFactor.mem_arcSet.mpr ⟨lt_of_le_of_ne (not_lt.mp h12)
        (sw.injective.ne hlt.ne).symm, π.apply_eq_iff.mp hπ_sw⟩, by simp [img, sw, asymm hlt]⟩
  have himg_inj (p₁) (hp₁ : p₁ ∈ π.arcSet) (p₂) (hp₂ : p₂ ∈ π.arcSet) (heq : img p₁ = img p₂) :
      p₁ = p₂ := by
    have hlt₁ := (Matrix.OneFactor.mem_arcSet.mp hp₁).1
    have hlt₂ := (Matrix.OneFactor.mem_arcSet.mp hp₂).1
    dsimp only [img] at heq; split_ifs at heq with h1 h2 h2
    · exact Prod.ext (sw.injective (Prod.mk.inj heq).1) (sw.injective (Prod.mk.inj heq).2)
    · exact (lt_asymm hlt₁ (sw.injective (Prod.mk.inj heq).2 ▸
        sw.injective (Prod.mk.inj heq).1 ▸ hlt₂)).elim
    · exact (lt_asymm hlt₁ (sw.injective (Prod.mk.inj heq).1 ▸
        sw.injective (Prod.mk.inj heq).2 ▸ hlt₂)).elim
    · exact Prod.ext (sw.injective (Prod.mk.inj heq).2) (sw.injective (Prod.mk.inj heq).1)
  rw [← Finset.prod_bij (fun p _ ↦ img p) himg_mem himg_inj himg_surj
    (fun p hp ↦ (hmap p hp).symm), Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
    mul_one, Finset.prod_const, card_flipArcs_eq_betweenPairCount π hxy hpair]

end ParitySwap

/-! ### 2. Topological Linear Order and Acyclic Walk Surgery -/

section WalkSurgery

/-- Every acyclic digraph admits a topological `LinearOrder` making all directed arcs strictly
increasing. -/
theorem exists_topological_linearOrder {V : Type*} {D : _root_.Digraph V}
    (hD : D.IsAcyclic) :
    ∃ ord : LinearOrder V, ∀ ⦃x y : V⦄, D.Adj x y → @LT.lt V ord.toLT x y :=
  _root_.Digraph.isAcyclic_iff_exists_linearOrder.mp hD

/-- Transport the source endpoint of a directed walk along `h : s₁ = s₂`. -/
@[expose] def ArrowWalk.castStart {V : Type*} {Q : V → V → Type*} {s₁ s₂ t : V}
    (h : s₁ = s₂) (p : _root_.TauCeti.ArrowWalk Q s₁ t) : _root_.TauCeti.ArrowWalk Q s₂ t :=
  h ▸ p

@[simp] theorem ArrowWalk.castStart_rfl {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : _root_.TauCeti.ArrowWalk Q s t) : ArrowWalk.castStart rfl p = p := by rfl

@[simp] theorem ArrowWalk.vertices_castStart {V : Type*} {Q : V → V → Type*} {s₁ s₂ t : V}
    (h : s₁ = s₂) (p : _root_.TauCeti.ArrowWalk Q s₁ t) :
    (ArrowWalk.castStart h p).vertices = p.vertices := by cases h; rfl

@[simp] theorem pathWeight_castStart {V R : Type*} [Monoid R] {Q : V → V → Type*}
    (w : ∀ x y, Q x y → R) {s₁ s₂ t : V} (h : s₁ = s₂) (p : _root_.TauCeti.ArrowWalk Q s₁ t) :
    pathWeight w (ArrowWalk.castStart h p) = pathWeight w p := by cases h; rfl

@[simp] theorem ArrowWalk.castStart_castStart {V : Type*} {Q : V → V → Type*} {s₁ s₂ s₃ t : V}
    (h₁ : s₁ = s₂) (h₂ : s₂ = s₃) (p : _root_.TauCeti.ArrowWalk Q s₁ t) :
    ArrowWalk.castStart h₂ (ArrowWalk.castStart h₁ p) = ArrowWalk.castStart (h₁.trans h₂) p := by
  cases h₁; cases h₂; rfl

/-- Transport both endpoints of an `ArrowWalk` along equalities `hs : s₁ = s₂` and
`ht : t₁ = t₂`. -/
@[expose] def castWalk {V : Type*} {Q : V → V → Type*} {s₁ s₂ t₁ t₂ : V}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (p : _root_.TauCeti.ArrowWalk Q s₁ t₁) :
    _root_.TauCeti.ArrowWalk Q s₂ t₂ := hs ▸ ht ▸ p

@[simp] theorem vertices_castWalk {V : Type*} {Q : V → V → Type*} {s₁ s₂ t₁ t₂ : V}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (p : _root_.TauCeti.ArrowWalk Q s₁ t₁) :
    (castWalk hs ht p).vertices = p.vertices := by cases hs; cases ht; rfl

@[simp] theorem pathWeight_castWalk {V R : Type*} [Monoid R] {Q : V → V → Type*}
    (w : ∀ x y, Q x y → R) {s₁ s₂ t₁ t₂ : V} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (p : _root_.TauCeti.ArrowWalk Q s₁ t₁) :
    pathWeight w (castWalk hs ht p) = pathWeight w p := by cases hs; cases ht; rfl

/-- Heterogeneous equality between `castWalk hs ht p` and `p`. -/
theorem heq_castWalk {V : Type*} {Q : V → V → Type*} {s₁ s₂ t₁ t₂ : V}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (p : _root_.TauCeti.ArrowWalk Q s₁ t₁) :
    HEq (castWalk hs ht p) p := by cases hs; cases ht; rfl

/-- Swap the prefixes `(→ z)` of two walks `p : s₁ → t₁` and `q : s₂ → t₂` at a shared vertex `z`,
returning a pair of walks `(s₂ → t₁, s₁ → t₂)`. -/
noncomputable def swapWalkPrefixes {V : Type*} {Q : V → V → Type*} {s₁ t₁ s₂ t₂ z : V}
    (p : _root_.TauCeti.ArrowWalk Q s₁ t₁) (q : _root_.TauCeti.ArrowWalk Q s₂ t₂)
    (hp : z ∈ p.vertices) (hq : z ∈ q.vertices) :
    _root_.TauCeti.ArrowWalk Q s₂ t₁ × _root_.TauCeti.ArrowWalk Q s₁ t₂ :=
  ((splitPrefix q hq).comp (splitSuffix p hp), (splitPrefix p hp).comp (splitSuffix q hq))

theorem swapWalkPrefixes_def {V : Type*} {Q : V → V → Type*} {s₁ t₁ s₂ t₂ z : V}
    (p : _root_.TauCeti.ArrowWalk Q s₁ t₁) (q : _root_.TauCeti.ArrowWalk Q s₂ t₂)
    (hp : z ∈ p.vertices) (hq : z ∈ q.vertices) :
    swapWalkPrefixes p q hp hq =
      ((splitPrefix q hq).comp (splitSuffix p hp), (splitPrefix p hp).comp (splitSuffix q hq)) := by
  rfl

/-- Spliced walk `(splitPrefix p hp).comp (splitSuffix q hq)` joining `p` and `q` at `z`. -/
@[expose] noncomputable def spliceWalk {V : Type*} {Q : V → V → Type*} {s₁ t₁ s₂ t₂ z : V}
    (p : _root_.TauCeti.ArrowWalk Q s₁ t₁) (q : _root_.TauCeti.ArrowWalk Q s₂ t₂)
    (hp : z ∈ p.vertices) (hq : z ∈ q.vertices) : _root_.TauCeti.ArrowWalk Q s₁ t₂ :=
  (splitPrefix p hp).comp (splitSuffix q hq)

private lemma start_mem_vertices_arrowWalk {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : _root_.TauCeti.ArrowWalk Q s t) : s ∈ p.vertices := by
  rw [_root_.TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]; simp

private lemma end_mem_vertices_arrowWalk {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : _root_.TauCeti.ArrowWalk Q s t) : t ∈ p.vertices :=
  List.mem_of_getLast? (_root_.TauCeti.ArrowWalk.vertices_getLast? p)

theorem mem_vertices_comp_iff' {V : Type*} {Q : V → V → Type*} {s z t x : V}
    (p₁ : _root_.TauCeti.ArrowWalk Q s z) (p₂ : _root_.TauCeti.ArrowWalk Q z t) :
    x ∈ (p₁.comp p₂).vertices ↔ x ∈ p₁.vertices ∨ x ∈ p₂.vertices := by
  rw [_root_.TauCeti.ArrowWalk.vertices_comp, List.mem_append]
  have hend : p₁.vertices.dropLast ++ [z] = p₁.vertices :=
    @_root_.Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ s z p₁
  refine ⟨fun h ↦ h.elim (fun hx ↦ Or.inl (hend ▸ List.mem_append_left _ hx)) Or.inr, fun h ↦ ?_⟩
  rcases h with hx | hx
  · rw [← hend, List.mem_append, List.mem_singleton] at hx
    exact hx.elim Or.inl fun hxz ↦ Or.inr (hxz ▸ start_mem_vertices_arrowWalk p₂)
  · exact Or.inr hx

theorem mem_vertices_spliceWalk {V : Type*} {Q : V → V → Type*} {s₁ t₁ s₂ t₂ z x : V}
    (p : _root_.TauCeti.ArrowWalk Q s₁ t₁) (q : _root_.TauCeti.ArrowWalk Q s₂ t₂)
    (hp : z ∈ p.vertices) (hq : z ∈ q.vertices) :
    x ∈ (spliceWalk p q hp hq).vertices ↔
      x ∈ (splitPrefix p hp).vertices ∨ x ∈ (splitSuffix q hq).vertices :=
  mem_vertices_comp_iff' _ _

theorem center_mem_spliceWalk {V : Type*} {Q : V → V → Type*} {s₁ t₁ s₂ t₂ z : V}
    (p : _root_.TauCeti.ArrowWalk Q s₁ t₁) (q : _root_.TauCeti.ArrowWalk Q s₂ t₂)
    (hp : z ∈ p.vertices) (hq : z ∈ q.vertices) : z ∈ (spliceWalk p q hp hq).vertices :=
  (mem_vertices_spliceWalk p q hp hq).mpr (Or.inr (start_mem_vertices_arrowWalk _))

theorem pathWeight_mul_spliceWalk {V R : Type*} [CommMonoid R] {Q : V → V → Type*}
    (w : ∀ x y, Q x y → R) {s₁ t₁ s₂ t₂ z : V}
    (p : _root_.TauCeti.ArrowWalk Q s₁ t₁) (q : _root_.TauCeti.ArrowWalk Q s₂ t₂)
    (hp : z ∈ p.vertices) (hq : z ∈ q.vertices) :
    pathWeight w (spliceWalk p q hp hq) * pathWeight w (spliceWalk q p hq hp) =
      pathWeight w p * pathWeight w q := by
  have hp_eq : pathWeight w p =
      pathWeight w (splitPrefix p hp) * pathWeight w (splitSuffix p hp) := by
    conv_lhs => rw [← splitPrefix_comp_splitSuffix p hp, pathWeight_comp]
  have hq_eq : pathWeight w q =
      pathWeight w (splitPrefix q hq) * pathWeight w (splitSuffix q hq) := by
    conv_lhs => rw [← splitPrefix_comp_splitSuffix q hq, pathWeight_comp]
  simp only [spliceWalk, pathWeight_comp, hp_eq, hq_eq]; ac_rfl

theorem spliceWalk_heq {V : Type*} {Q : V → V → Type*} {s₁ t₁ t₁' s₂ t₂ t₂' z z' : V}
    (hz : z = z') (ht₁ : t₁ = t₁') (ht₂ : t₂ = t₂')
    (p : _root_.TauCeti.ArrowWalk Q s₁ t₁) (p' : _root_.TauCeti.ArrowWalk Q s₁ t₁')
    (q : _root_.TauCeti.ArrowWalk Q s₂ t₂) (q' : _root_.TauCeti.ArrowWalk Q s₂ t₂')
    (hp : z ∈ p.vertices) (hp' : z' ∈ p'.vertices)
    (hq : z ∈ q.vertices) (hq' : z' ∈ q'.vertices)
    (heqp : HEq p p') (heqq : HEq q q') :
    HEq (spliceWalk p q hp hq) (spliceWalk p' q' hp' hq') := by
  cases hz; cases ht₁; cases ht₂; cases eq_of_heq heqp; cases eq_of_heq heqq; rfl

theorem spliceWalk_involutive {V : Type*} {Q : V → V → Type*}
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {s₁ t₁ s₂ t₂ z : V}
    (p : _root_.TauCeti.ArrowWalk Q s₁ t₁) (q : _root_.TauCeti.ArrowWalk Q s₂ t₂)
    (hp : z ∈ p.vertices) (hq : z ∈ q.vertices)
    (hp' : z ∈ (spliceWalk p q hp hq).vertices) (hq' : z ∈ (spliceWalk q p hq hp).vertices) :
    spliceWalk (spliceWalk p q hp hq) (spliceWalk q p hq hp) hp' hq' = p := by
  obtain ⟨hpre, _⟩ := splitPrefix_splitSuffix_eq_of_comp hacyc hp' (splitPrefix p hp)
    (splitSuffix q hq) rfl
  obtain ⟨_, hsuf⟩ := splitPrefix_splitSuffix_eq_of_comp hacyc hq' (splitPrefix q hq)
    (splitSuffix p hp) rfl
  change (splitPrefix (spliceWalk p q hp hq) hp').comp
    (splitSuffix (spliceWalk q p hq hp) hq') = p
  rw [hpre, hsuf, splitPrefix_comp_splitSuffix]

private lemma ord_bounds_of_mem_vertices {V : Type*} (ord : LinearOrder V) {D : _root_.Digraph V}
    (hord : ∀ ⦃x y : V⦄, D.Adj x y → @LT.lt V ord.toLT x y) {a b y : V}
    (q : _root_.TauCeti.ArrowWalk D.AdjHom a b) (hy : y ∈ q.vertices) :
    @LE.le V ord.toLE a y ∧ @LE.le V ord.toLE y b := by
  let _ := ord; let _ : _root_.Quiver V := ⟨D.AdjHom⟩
  induction q generalizing y with
  | nil =>
    rw [show (_root_.Quiver.Path.nil : _root_.TauCeti.ArrowWalk D.AdjHom a a) =
      _root_.TauCeti.ArrowWalk.nil a from rfl, _root_.TauCeti.ArrowWalk.vertices_nil,
      List.mem_singleton] at hy
    subst hy; exact ⟨le_rfl, le_rfl⟩
  | @cons u v q e ih =>
    have hstep : u < v := hord e.down
    rw [show (_root_.Quiver.Path.cons q e : _root_.TauCeti.ArrowWalk D.AdjHom a v) = q.cons e
      from rfl, _root_.TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hy
    rcases hy with hyq | rfl
    · exact ⟨(ih hyq).1, (ih hyq).2.trans hstep.le⟩
    · exact ⟨(ih (end_mem_vertices_arrowWalk q)).1.trans hstep.le, le_rfl⟩

theorem ord_le_of_mem_splitPrefix {V : Type*} (ord : LinearOrder V) {D : _root_.Digraph V}
    (hord : ∀ ⦃x y : V⦄, D.Adj x y → @LT.lt V ord.toLT x y) {s t z x : V}
    {p : _root_.TauCeti.ArrowWalk D.AdjHom s t} (hz : z ∈ p.vertices)
    (hx : x ∈ (splitPrefix p hz).vertices) : @LE.le V ord.toLE x z :=
  (ord_bounds_of_mem_vertices ord hord (splitPrefix p hz) hx).2

theorem ord_le_of_mem_splitSuffix {V : Type*} (ord : LinearOrder V) {D : _root_.Digraph V}
    (hord : ∀ ⦃x y : V⦄, D.Adj x y → @LT.lt V ord.toLT x y) {s t z x : V}
    {p : _root_.TauCeti.ArrowWalk D.AdjHom s t} (hz : z ∈ p.vertices)
    (hx : x ∈ (splitSuffix p hz).vertices) : @LE.le V ord.toLE z x :=
  (ord_bounds_of_mem_vertices ord hord (splitSuffix p hz) hx).1

end WalkSurgery

/-! ### 3. Paired Path Families -/

section PairedFamily

variable {V : Type*} {m n : ℕ} {r p : Fin m → ℕ} {s q : Fin n → ℕ}

/-- A **paired path family** `(π, P_1, …, P_m, Q_1, …, Q_n)` associated to a 1-factor
`π : Matrix.OneFactor M` in the graphic Pfaffian expansion of `blockPfaffianMatrix` (`\label{pf2}`,
lines 1043–1056). -/
structure PairedPathFamily (D : _root_.Digraph V)
    (u : ∀ k, Fin (r k) → V) (v : ∀ l, Fin (s l) → V)
    (I : ∀ k, Fin (p k) → V) (J : ∀ l, Fin (q l) → V)
    {M : ℕ} (heven : ∑ k, r k + ∑ l, s l = 2 * M) where
  /-- Underlying 1-factor on `Fin (2 * M)`. -/
  π : Matrix.OneFactor M
  /-- Admissibility: all `u`-`u` and `v`-`v` chords of `π` remain within a single block. -/
  adm : IsAdmissibleOneFactor r s heven π
  /-- Target assignment for each `a : SrcIdx r`. -/
  endU : ∀ a : SrcIdx r, Fin (p a.1) ⊕ TgtIdx s
  /-- Source assignment for each `c : TgtIdx s`. -/
  startV : ∀ c : TgtIdx s, Fin (q c.1) ⊕ SrcIdx r
  /-- `endU a = .inr c` iff `π` pairs `a` with `c`. -/
  endU_inr_iff : ∀ a c, endU a = .inr c ↔ uvPaired r s heven π a c
  /-- `startV c = .inr a` iff `π` pairs `a` with `c`. -/
  startV_inr_iff : ∀ c a, startV c = .inr a ↔ uvPaired r s heven π a c
  /-- Directed walk starting at `u a.1 a.2` to its assigned target. -/
  walkU : ∀ a : SrcIdx r,
    _root_.TauCeti.ArrowWalk D.AdjHom (u a.1 a.2) ((endU a).elim (I a.1) fun c ↦ v c.1 c.2)
  /-- Directed walk ending at `v c.1 c.2` from its assigned source. -/
  walkV : ∀ c : TgtIdx s,
    _root_.TauCeti.ArrowWalk D.AdjHom ((startV c).elim (J c.1) fun a ↦ u a.1 a.2) (v c.1 c.2)
  /-- Equality of the shared walk whenever `a` and `c` are `uvPaired` in `π`. -/
  walk_match : ∀ a c, uvPaired r s heven π a c → HEq (walkU a) (walkV c)

section PairedFamilyAPI

variable {D : _root_.Digraph V} {u : ∀ k, Fin (r k) → V} {v : ∀ l, Fin (s l) → V}
  {I : ∀ k, Fin (p k) → V} {J : ∀ l, Fin (q l) → V} {M : ℕ}
  {heven : ∑ k, r k + ∑ l, s l = 2 * M}

@[ext] theorem PairedPathFamily.ext {cfg₁ cfg₂ : PairedPathFamily D u v I J heven}
    (hπ : cfg₁.π = cfg₂.π) (heU : cfg₁.endU = cfg₂.endU) (hsV : cfg₁.startV = cfg₂.startV)
    (hwU : ∀ a, HEq (cfg₁.walkU a) (cfg₂.walkU a))
    (hwV : ∀ c, HEq (cfg₁.walkV c) (cfg₂.walkV c)) : cfg₁ = cfg₂ := by
  rcases cfg₁ with ⟨π₁, _, eU₁, sV₁, _, _, wU₁, wV₁, _⟩
  rcases cfg₂ with ⟨π₂, _, eU₂, sV₂, _, _, wU₂, wV₂, _⟩
  dsimp only at hπ heU hsV hwU hwV; subst hπ heU hsV
  have h1 : wU₁ = wU₂ := funext fun a ↦ eq_of_heq (hwU a)
  have h2 : wV₁ = wV₂ := funext fun c ↦ eq_of_heq (hwV c)
  subst h1 h2; rfl

/-- On a finite acyclic digraph, `PairedPathFamily D u v I J heven` is finite. -/
theorem finite_pairedPathFamily [Finite V] (hD : D.IsAcyclic) :
    Finite (PairedPathFamily D u v I J heven) := by
  have hQ := D.isAcyclic_iff_quiverIsAcyclic.mp hD
  let W_U (eU : ∀ a : SrcIdx r, Fin (p a.1) ⊕ TgtIdx s) :=
    ∀ a : SrcIdx r, _root_.TauCeti.ArrowWalk D.AdjHom (u a.1 a.2)
      ((eU a).elim (I a.1) fun c ↦ v c.1 c.2)
  let W_V (sV : ∀ c : TgtIdx s, Fin (q c.1) ⊕ SrcIdx r) :=
    ∀ c : TgtIdx s, _root_.TauCeti.ArrowWalk D.AdjHom
      ((sV c).elim (J c.1) fun a ↦ u a.1 a.2) (v c.1 c.2)
  have hU (eU) : Finite (W_U eU) := @Pi.finite _ _ _ fun _ ↦ finite_arrowWalk_of_isAcyclic hQ _ _
  have hV (sV) : Finite (W_V sV) := @Pi.finite _ _ _ fun _ ↦ finite_arrowWalk_of_isAcyclic hQ _ _
  have hRaw : Finite (Σ _ : Matrix.OneFactor M, Σ eU, Σ sV, Σ _ : W_U eU, W_V sV) :=
    @Finite.instSigma _ _ inferInstance fun _ ↦
      @Finite.instSigma _ _ inferInstance fun eU ↦
        @Finite.instSigma _ _ inferInstance fun sV ↦
          @Finite.instSigma _ _ (hU eU) fun _ ↦ hV sV
  refine @Finite.of_injective _ _ hRaw
    (fun cfg ↦ ⟨cfg.π, cfg.endU, cfg.startV, cfg.walkU, cfg.walkV⟩) ?_
  rintro ⟨π₁, _, eU₁, sV₁, _, _, wU₁, wV₁, _⟩ ⟨π₂, _, eU₂, sV₂, _, _, wU₂, wV₂, _⟩ h
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h1)
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h2)
  obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h3)
  cases eq_of_heq h4; rfl

/-- Discrete order-sign factor contributed by an arc `arc` in `PairedPathFamily`. -/
def PairedPathFamily.arcSign (cfg : PairedPathFamily D u v I J heven)
    (arc : Fin (2 * M) × Fin (2 * M)) : ℤ :=
  match (pfaffianIdxEquiv r s heven).symm arc.1, (pfaffianIdxEquiv r s heven).symm arc.2 with
  | .inl a₁, .inl a₂ =>
    if h : a₁.1 = a₂.1 then
      match cfg.endU a₁, cfg.endU a₂ with
      | .inl α₁, .inl α₂ => ordSign α₁ (h ▸ α₂)
      | _, _ => 1
    else 1
  | .inr c₁, .inr c₂ =>
    if h : c₁.1 = c₂.1 then
      match cfg.startV c₁, cfg.startV c₂ with
      | .inl β₁, .inl β₂ => ordSign (h ▸ β₂) β₁
      | _, _ => 1
    else 1
  | _, _ => 1

@[simp] theorem PairedPathFamily.arcSign_inl_inl (cfg : PairedPathFamily D u v I J heven)
    (a₁ a₂ : SrcIdx r) :
    cfg.arcSign (pfaffianIdxEquiv r s heven (.inl a₁), pfaffianIdxEquiv r s heven (.inl a₂)) =
      if h : a₁.1 = a₂.1 then
        match cfg.endU a₁, cfg.endU a₂ with
        | .inl α₁, .inl α₂ => ordSign α₁ (h ▸ α₂)
        | _, _ => 1
      else 1 := by simp [arcSign]; split_ifs <;> rfl

@[simp] theorem PairedPathFamily.arcSign_inr_inr (cfg : PairedPathFamily D u v I J heven)
    (c₁ c₂ : TgtIdx s) :
    cfg.arcSign (pfaffianIdxEquiv r s heven (.inr c₁), pfaffianIdxEquiv r s heven (.inr c₂)) =
      if h : c₁.1 = c₂.1 then
        match cfg.startV c₁, cfg.startV c₂ with
        | .inl β₁, .inl β₂ => ordSign (h ▸ β₂) β₁
        | _, _ => 1
      else 1 := by simp [arcSign]; split_ifs <;> rfl

@[simp] theorem PairedPathFamily.arcSign_inl_inr (cfg : PairedPathFamily D u v I J heven)
    (a : SrcIdx r) (c : TgtIdx s) :
    cfg.arcSign (pfaffianIdxEquiv r s heven (.inl a), pfaffianIdxEquiv r s heven (.inr c)) = 1 :=
  by simp [arcSign]

@[simp] theorem PairedPathFamily.arcSign_inr_inl (cfg : PairedPathFamily D u v I J heven)
    (c : TgtIdx s) (a : SrcIdx r) :
    cfg.arcSign (pfaffianIdxEquiv r s heven (.inr c), pfaffianIdxEquiv r s heven (.inl a)) = 1 :=
  by simp [arcSign]

/-- Total integer sign `(Matrix.oneFactorSign cfg.π : ℤ) * ∏ arc ∈ cfg.π.arcSet, cfg.arcSign arc`
of a `PairedPathFamily`. -/
def PairedPathFamily.sign (cfg : PairedPathFamily D u v I J heven) : ℤ :=
  (Matrix.oneFactorSign cfg.π : ℤ) * ∏ arc ∈ cfg.π.arcSet, cfg.arcSign arc

theorem PairedPathFamily.sign_def (cfg : PairedPathFamily D u v I J heven) :
    cfg.sign = (Matrix.oneFactorSign cfg.π : ℤ) * ∏ arc ∈ cfg.π.arcSet, cfg.arcSign arc := by rfl

/-- Multiplicative path weight of a `PairedPathFamily`. -/
def PairedPathFamily.weight {R : Type*} [CommMonoid R] (w : ∀ x y, D.AdjHom x y → R)
    (cfg : PairedPathFamily D u v I J heven) : R :=
  (∏ a : SrcIdx r, pathWeight w (cfg.walkU a)) *
    ∏ c : TgtIdx s, if (cfg.startV c).isLeft then pathWeight w (cfg.walkV c) else 1

theorem PairedPathFamily.weight_def {R : Type*} [CommMonoid R] (w : ∀ x y, D.AdjHom x y → R)
    (cfg : PairedPathFamily D u v I J heven) :
    cfg.weight w = (∏ a : SrcIdx r, pathWeight w (cfg.walkU a)) *
      ∏ c : TgtIdx s, if (cfg.startV c).isLeft then pathWeight w (cfg.walkV c) else 1 := by rfl

/-- Pairwise vertex-disjointness of all `u`-started walks in a `PairedPathFamily`. -/
def PairedPathFamily.IsUDisjoint (cfg : PairedPathFamily D u v I J heven) : Prop :=
  Pairwise fun a₁ a₂ ↦ AreVertexDisjoint (cfg.walkU a₁) (cfg.walkU a₂)

theorem PairedPathFamily.isUDisjoint_iff {cfg : PairedPathFamily D u v I J heven} :
    cfg.IsUDisjoint ↔ Pairwise fun a₁ a₂ ↦ AreVertexDisjoint (cfg.walkU a₁) (cfg.walkU a₂) := by
  rfl

/-- Pairwise vertex-disjointness of all `v`-ended walks in a `PairedPathFamily`. -/
def PairedPathFamily.IsVDisjoint (cfg : PairedPathFamily D u v I J heven) : Prop :=
  Pairwise fun c₁ c₂ ↦ AreVertexDisjoint (cfg.walkV c₁) (cfg.walkV c₂)

theorem PairedPathFamily.isVDisjoint_iff {cfg : PairedPathFamily D u v I J heven} :
    cfg.IsVDisjoint ↔ Pairwise fun c₁ c₂ ↦ AreVertexDisjoint (cfg.walkV c₁) (cfg.walkV c₂) := by
  rfl

/-- Combined vertex-disjointness predicate (`IsUDisjoint ∧ IsVDisjoint`) characterizing fixed
points of `blockPathInvolution`. -/
def PairedPathFamily.IsAllDisjoint (cfg : PairedPathFamily D u v I J heven) : Prop :=
  cfg.IsUDisjoint ∧ cfg.IsVDisjoint

theorem PairedPathFamily.isAllDisjoint_iff {cfg : PairedPathFamily D u v I J heven} :
    cfg.IsAllDisjoint ↔ cfg.IsUDisjoint ∧ cfg.IsVDisjoint := by rfl

/-- When `π` pairs `a` with another `SrcIdx` vertex `b`, `cfg.endU a` lies in `I`. -/
theorem PairedPathFamily.endU_isLeft_of_inl_pair (cfg : PairedPathFamily D u v I J heven)
    {a b : SrcIdx r} (h : cfg.π (pfaffianIdxEquiv r s heven (.inl a)) =
      pfaffianIdxEquiv r s heven (.inl b)) : (cfg.endU a).isLeft := by
  rcases hU : cfg.endU a with _ | c; · rfl
  have huv := uvPaired_iff.mp ((cfg.endU_inr_iff a c).mp hU)
  exact (Sum.inl_ne_inr ((pfaffianIdxEquiv r s heven).injective (h.symm.trans huv))).elim

/-- When `π` pairs `c` with another `TgtIdx` vertex `d`, `cfg.startV c` lies in `J`. -/
theorem PairedPathFamily.startV_isLeft_of_inr_pair (cfg : PairedPathFamily D u v I J heven)
    {c d : TgtIdx s} (h : cfg.π (pfaffianIdxEquiv r s heven (.inr c)) =
      pfaffianIdxEquiv r s heven (.inr d)) : (cfg.startV c).isLeft := by
  rcases hV : cfg.startV c with _ | a; · rfl
  have huv := cfg.π.apply_eq_iff.mp (uvPaired_iff.mp ((cfg.startV_inr_iff c a).mp hV))
  exact (Sum.inr_ne_inl ((pfaffianIdxEquiv r s heven).injective (h.symm.trans huv))).elim

/-- Shared vertex list and path weight on any `uvPaired` pair `(a, c)`. -/
theorem PairedPathFamily.vertices_walkU_eq_walkV (cfg : PairedPathFamily D u v I J heven)
    {a : SrcIdx r} {c : TgtIdx s} (huv : uvPaired r s heven cfg.π a c) :
    (cfg.walkU a).vertices = (cfg.walkV c).vertices ∧
      ∀ {R : Type*} [Monoid R] (w : ∀ x y, D.AdjHom x y → R),
        pathWeight w (cfg.walkU a) = pathWeight w (cfg.walkV c) := by
  have ha : cfg.endU a = .inr c := (cfg.endU_inr_iff a c).mpr huv
  have hc : cfg.startV c = .inr a := (cfg.startV_inr_iff c a).mpr huv
  have h1 : (cfg.endU a).elim (I a.1) (fun c₀ ↦ v c₀.1 c₀.2) = v c.1 c.2 := by simp [ha]
  have h2 : (cfg.startV c).elim (J c.1) (fun a₀ ↦ u a₀.1 a₀.2) = u a.1 a.2 := by simp [hc]
  have heq : castWalk rfl h1 (cfg.walkU a) = castWalk h2 rfl (cfg.walkV c) :=
    eq_of_heq ((heq_castWalk _ _ _).trans ((cfg.walk_match a c huv).trans
      (heq_castWalk _ _ _).symm))
  refine ⟨by rw [← vertices_castWalk rfl h1, heq, vertices_castWalk], fun w ↦ ?_⟩
  rw [← pathWeight_castWalk w rfl h1, heq, pathWeight_castWalk]

theorem PairedPathFamily.weight_eq_dual {R : Type*} [CommMonoid R]
    (w : ∀ x y, D.AdjHom x y → R) (cfg : PairedPathFamily D u v I J heven) :
    cfg.weight w = (∏ a : SrcIdx r, if (cfg.endU a).isLeft then pathWeight w (cfg.walkU a) else 1) *
      ∏ c : TgtIdx s, pathWeight w (cfg.walkV c) := by
  classical
  rw [weight_def]
  have hU : (∏ a : SrcIdx r, pathWeight w (cfg.walkU a)) =
      (∏ a : SrcIdx r, if (cfg.endU a).isLeft then pathWeight w (cfg.walkU a) else 1) *
        ∏ a : SrcIdx r with ¬ (cfg.endU a).isLeft, pathWeight w (cfg.walkU a) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun a : SrcIdx r ↦ (cfg.endU a).isLeft)]
    congr 1; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hV : (∏ c : TgtIdx s, pathWeight w (cfg.walkV c)) =
      (∏ c : TgtIdx s, if (cfg.startV c).isLeft then pathWeight w (cfg.walkV c) else 1) *
        ∏ c : TgtIdx s with ¬ (cfg.startV c).isLeft, pathWeight w (cfg.walkV c) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun c : TgtIdx s ↦ (cfg.startV c).isLeft)]
    congr 1; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hmatch : (∏ a : SrcIdx r with ¬ (cfg.endU a).isLeft, pathWeight w (cfg.walkU a)) =
      ∏ c : TgtIdx s with ¬ (cfg.startV c).isLeft, pathWeight w (cfg.walkV c) := by
    let g : ∀ a : SrcIdx r, ¬ (cfg.endU a).isLeft → TgtIdx s := fun a ha ↦
      Sum.casesOn (motive := fun t ↦ ¬ t.isLeft → TgtIdx s) (cfg.endU a)
        (fun _ h ↦ (h rfl).elim) (fun c _ ↦ c) ha
    have hg_inr (a : SrcIdx r) (ha : ¬ (cfg.endU a).isLeft) : cfg.endU a = .inr (g a ha) := by
      dsimp only [g]
      have aux : ∀ (t : Fin (p a.1) ⊕ TgtIdx s) (hnt : ¬ t.isLeft),
          t = .inr (Sum.casesOn (motive := fun t ↦ ¬ t.isLeft → TgtIdx s) t
            (fun _ h ↦ (h rfl).elim) (fun c _ ↦ c) hnt) := by
        rintro (β | c) hnt; · exact (hnt rfl).elim
        · rfl
      exact aux (cfg.endU a) ha
    refine Finset.prod_bij (fun a ha ↦ g a (Finset.mem_filter.mp ha).2)
      (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun c hc ↦ ?_) (fun a ha ↦ ?_)
    · have ha' := (Finset.mem_filter.mp ha).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hV := (cfg.startV_inr_iff (g a ha') a).mpr ((cfg.endU_inr_iff a _).mp (hg_inr a ha'))
      rw [hV]; simp
    · have huv1 := (cfg.startV_inr_iff _ a₁).mpr
        ((cfg.endU_inr_iff a₁ _).mp (hg_inr a₁ (Finset.mem_filter.mp ha₁).2))
      have huv2 := (cfg.startV_inr_iff _ a₂).mpr
        ((cfg.endU_inr_iff a₂ _).mp (hg_inr a₂ (Finset.mem_filter.mp ha₂).2))
      rw [heq] at huv1; exact Sum.inr.inj (huv1.symm.trans huv2)
    · rcases hs : cfg.startV c with _ | a; · exact ((Finset.mem_filter.mp hc).2 (by simp [hs])).elim
      have heu := (cfg.endU_inr_iff a c).mpr ((cfg.startV_inr_iff c a).mp hs)
      have ha' : ¬ (cfg.endU a).isLeft := by simp [heu]
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, ?_⟩
      exact Sum.inr.inj ((hg_inr a ha').symm.trans heu)
    · have ha' := (Finset.mem_filter.mp ha).2
      exact (cfg.vertices_walkU_eq_walkV ((cfg.endU_inr_iff a _).mp (hg_inr a ha'))).2 w
  rw [hU, hV, hmatch]; ac_rfl

theorem PairedPathFamily.ext_of_unmatchedV {cfg₁ cfg₂ : PairedPathFamily D u v I J heven}
    (hπ : cfg₁.π = cfg₂.π) (heU : cfg₁.endU = cfg₂.endU) (hsV : cfg₁.startV = cfg₂.startV)
    (hwU : ∀ a, HEq (cfg₁.walkU a) (cfg₂.walkU a))
    (hwV : ∀ c, (cfg₁.startV c).isLeft → HEq (cfg₁.walkV c) (cfg₂.walkV c)) : cfg₁ = cfg₂ := by
  refine PairedPathFamily.ext hπ heU hsV hwU fun c ↦ ?_
  have aux : ∀ (t : Fin (q c.1) ⊕ SrcIdx r) (ht : cfg₁.startV c = t),
      HEq (cfg₁.walkV c) (cfg₂.walkV c) := by
    rintro (β | a) ht
    · exact hwV c (by simp [ht])
    · have huv₁ := (cfg₁.startV_inr_iff c a).mp ht
      exact (cfg₁.walk_match a c huv₁).symm.trans ((hwU a).trans (cfg₂.walk_match a c (hπ ▸ huv₁)))
  exact aux (cfg₁.startV c) rfl

theorem PairedPathFamily.ext_of_unmatchedU {cfg₁ cfg₂ : PairedPathFamily D u v I J heven}
    (hπ : cfg₁.π = cfg₂.π) (heU : cfg₁.endU = cfg₂.endU) (hsV : cfg₁.startV = cfg₂.startV)
    (hwU : ∀ a, (cfg₁.endU a).isLeft → HEq (cfg₁.walkU a) (cfg₂.walkU a))
    (hwV : ∀ c, HEq (cfg₁.walkV c) (cfg₂.walkV c)) : cfg₁ = cfg₂ := by
  refine PairedPathFamily.ext hπ heU hsV (fun a ↦ ?_) hwV
  have aux : ∀ (t : Fin (p a.1) ⊕ TgtIdx s) (ht : cfg₁.endU a = t),
      HEq (cfg₁.walkU a) (cfg₂.walkU a) := by
    rintro (α | c) ht
    · exact hwU a (by simp [ht])
    · have huv₁ := (cfg₁.endU_inr_iff a c).mp ht
      exact (cfg₁.walk_match a c huv₁).trans ((hwV c).trans (cfg₂.walk_match a c (hπ ▸ huv₁)).symm)
  exact aux (cfg₁.endU a) rfl

end PairedFamilyAPI

end PairedFamily

end PathPfaffians
end Papers.arxiv_2404_00281
