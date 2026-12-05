module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Cerbai, Anders Claesson, Bruce E.
   Sagan, "Modified difference ascent sequences and Fishburn structures", arXiv:2406.12610,
   https://arxiv.org/abs/2406.12610, DOI: https://doi.org/10.1016/j.disc.2025.114719. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Mathlib.Combinatorics.Enumerative.DyckWord

/-!
# Head Decomposition and the Standard Bijection on $213$-Avoiding Permutations

This module formalizes the recursive head decomposition $\pi = p_1 L R$ and the standard bijection
$\phi : \mathfrak{S}_n(213) \simeq \mathrm{Dyck}_n$ from Section 8 of Giulio Cerbai, Anders
Claesson, and Bruce E. Sagan, *Modified difference ascent sequences and Fishburn structures*,
`arXiv:2406.12610` (`mda.tex`, lines 2955–2977), under standard Lean
axioms.

## Main declarations

- `head_lt_of_le_sub`, `lt_head_of_sub_lt`: separation of entries before and after the position of
  the value `0` in a `213`-avoiding permutation.
- `headLeftPerm`, `headRightPerm`, `headGlueCast`, `headDecompEquiv`: recursive decomposition
  $\pi = p_1 L R$ of $\mathfrak{S}_{n+1}(213)$ into the head value $p_1$ and smaller `213`-avoiding
  permutations $L$ and $R$.
- `phiEquiv`, `phiEquiv_zero`, `phiEquiv_succ`: recursive bijection
  $\phi : \mathfrak{S}_n(213) \simeq \mathrm{Dyck}_n$ sending $\pi = p_1 L R$ to
  $\mathrm{U}\phi(L)\mathrm{D}\phi(R)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_12610

open Function

/-! ### Decomposition $\pi = p_1 L R$ of $213$-avoiding permutations -/

private def castPerm {a b : ℕ} (h : a = b) (π : Equiv.Perm (Fin a)) : Equiv.Perm (Fin b) :=
  Equiv.permCongr (Fin.castOrderIso h).toEquiv π

private lemma castPerm_rfl {a : ℕ} (h : a = a) (π : Equiv.Perm (Fin a)) :
    castPerm h π = π := Equiv.ext fun _ ↦ rfl

private lemma val_castPerm {a b : ℕ} (h : a = b) (π : Equiv.Perm (Fin a)) (i : Fin b) :
    (castPerm h π i).val = (π ⟨i.val, by omega⟩).val := rfl

private lemma gt_head_of_lt_of_gt_head {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hπ : π.AvoidsPattern PatternPerm.perm213) {p q : Fin (n + 1)} (hp0 : 0 < p) (hpq : p < q)
    (hq : π 0 < π q) : π 0 < π p := by
  by_contra hle
  exact (Equiv.Perm.avoidsPattern_perm213_iff π).mp hπ 0 p q hp0 hpq
    ⟨lt_of_le_of_ne (not_lt.mp hle) (fun heq ↦ hp0.ne' (π.injective heq)), hq⟩

/-- In a `213`-avoiding permutation `π : Equiv.Perm (Fin (n + 1))`, the `n - (π 0).val` entries
immediately following `0` are strictly larger than `π 0`. -/
theorem head_lt_of_le_sub {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hπ : π.AvoidsPattern PatternPerm.perm213) {p : Fin (n + 1)} (hp0 : 0 < p.val)
    (hp : p.val ≤ n - (π 0).val) : π 0 < π p := by
  by_contra hle
  have hlt0 : π p < π 0 := lt_of_le_of_ne (not_lt.mp hle) fun heq ↦
    hp0.ne' (congrArg Fin.val (π.injective heq))
  have hsub : ∀ q : Fin (n + 1), p ≤ q → (π q).val < (π 0).val := fun q hpq ↦ by
    rcases eq_or_lt_of_le hpq with rfl | hlt; · exact hlt0
    · by_contra hge
      have h0q : π 0 < π q := lt_of_le_of_ne (not_lt.mp hge) fun heq ↦
        (hp0.trans_le hpq).ne' (congrArg Fin.val (π.injective heq.symm))
      exact (Equiv.Perm.avoidsPattern_perm213_iff π).mp hπ 0 p q hp0 hlt ⟨hlt0, h0q⟩
  let f : Fin (n + 1 - p.val) → Fin (π 0).val := fun t ↦
    ⟨(π ⟨p.val + t.val, by omega⟩).val, hsub _ (Fin.le_def.mpr (by dsimp; omega))⟩
  have hf : Function.Injective f := fun t₁ t₂ heq ↦ Fin.ext <| by
    have hval : (f t₁).val = (f t₂).val := congrArg Fin.val heq; dsimp only [f] at hval
    have hv := congrArg Fin.val (π.injective (Fin.ext hval)); dsimp at hv; omega
  have hcard := Fintype.card_le_of_injective f hf; simp only [Fintype.card_fin] at hcard; omega

/-- In a `213`-avoiding permutation `π : Equiv.Perm (Fin (n + 1))`, every entry beyond index
`n - (π 0).val` is strictly smaller than `π 0`. -/
theorem lt_head_of_sub_lt {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hπ : π.AvoidsPattern PatternPerm.perm213) {q : Fin (n + 1)} (hq : n - (π 0).val < q.val) :
    π q < π 0 := by
  by_contra hle
  have h0q : π 0 < π q := lt_of_le_of_ne (not_lt.mp hle) fun heq ↦ by
    have hq0 : q.val = 0 := congrArg Fin.val (π.injective heq.symm); have := (π 0).isLt; omega
  have hgt0 : ∀ p : Fin (n + 1), 0 < p.val → p ≤ q → (π 0).val < (π p).val := fun p hp0 hpq ↦
    (eq_or_lt_of_le hpq).elim (fun h ↦ h ▸ h0q) fun hlt ↦ gt_head_of_lt_of_gt_head hπ hp0 hlt h0q
  let f : Fin q.val → Fin (n - (π 0).val) := fun t ↦
    ⟨(π ⟨t.val + 1, by omega⟩).val - ((π 0).val + 1), by
      have h1 := hgt0 ⟨t.val + 1, by omega⟩ (Nat.succ_pos _) (Fin.le_def.mpr (by dsimp; omega))
      have h2 := (π ⟨t.val + 1, by omega⟩).isLt; omega⟩
  have hf : Function.Injective f := fun t₁ t₂ heq ↦ Fin.ext <| by
    have h1 := hgt0 ⟨t₁.val + 1, by omega⟩ (Nat.succ_pos _) (Fin.le_def.mpr (by dsimp; omega))
    have h2 := hgt0 ⟨t₂.val + 1, by omega⟩ (Nat.succ_pos _) (Fin.le_def.mpr (by dsimp; omega))
    have hval := congrArg Fin.val heq; dsimp [f] at hval
    have hv := congrArg Fin.val (π.injective (Fin.ext (show (π ⟨t₁.val + 1, by omega⟩).val =
        (π ⟨t₂.val + 1, by omega⟩).val by omega)))
    dsimp at hv; omega
  have hcard := Fintype.card_le_of_injective f hf; simp only [Fintype.card_fin] at hcard
  have hqlt : q.val ≤ n := Nat.lt_succ_iff.mp q.isLt; omega

/-- Left block `L` in the head decomposition `π = p_1 L R` of a `213`-avoiding permutation. -/
def headLeftPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hπ : π.AvoidsPattern PatternPerm.perm213) : Equiv.Perm (Fin (n - (π 0).val)) :=
  let v := (π 0).val; let ℓ := n - v
  have hb : ∀ p : Fin ℓ, v + 1 ≤ (π ⟨p.val + 1, by omega⟩).val := fun p ↦
    head_lt_of_le_sub hπ (Nat.succ_pos p.val) (Nat.succ_le_of_lt p.isLt)
  have hi : ∀ y : Fin ℓ, 1 ≤ (π.symm ⟨y.val + v + 1, by have := y.isLt; omega⟩).val ∧
      (π.symm ⟨y.val + v + 1, by have := y.isLt; omega⟩).val ≤ ℓ := fun y ↦ by
    let x := π.symm ⟨y.val + v + 1, by have := y.isLt; omega⟩
    have hx : (π x).val = y.val + v + 1 := congrArg Fin.val (π.apply_symm_apply _)
    refine ⟨Nat.pos_of_ne_zero fun hx0 ↦ ?_, by_contra fun hgt ↦ ?_⟩
    · have : x = 0 := Fin.ext hx0; rw [this] at hx; dsimp [v] at hx; omega
    · have hlt := lt_head_of_sub_lt hπ (not_le.mp hgt); change (π x).val < v at hlt; omega
  { toFun := fun p ↦ ⟨(π ⟨p.val + 1, by omega⟩).val - (v + 1), by
      have := hb p; have := (π ⟨p.val + 1, by omega⟩).isLt; omega⟩
    invFun := fun y ↦ ⟨(π.symm ⟨y.val + v + 1, by have := y.isLt; omega⟩).val - 1, by
      have := (hi y).1; have := (hi y).2; omega⟩
    left_inv := fun p ↦ Fin.ext <| by
      have hp := hb p
      have h := congrArg Fin.val (π.symm_apply_eq.mpr
        (Fin.ext (show (⟨(π ⟨p.val + 1, by omega⟩).val - (v + 1) + v + 1,
          by have := (π ⟨p.val + 1, by omega⟩).isLt; omega⟩ : Fin (n + 1)).val =
          (π ⟨p.val + 1, by omega⟩).val by dsimp; omega)))
      dsimp at h ⊢; omega
    right_inv := fun y ↦ Fin.ext <| by
      have hy := (hi y).1
      have h1 : (⟨(π.symm ⟨y.val + v + 1, by have := y.isLt; omega⟩).val - 1 + 1,
          by have := (π.symm ⟨y.val + v + 1, by have := y.isLt; omega⟩).isLt; omega⟩ :
          Fin (n + 1)) = π.symm ⟨y.val + v + 1, by have := y.isLt; omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h := congrArg Fin.val ((congrArg π h1).trans (π.apply_symm_apply _))
      dsimp at h ⊢; omega }

@[simp, grind =] theorem val_headLeftPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hπ : π.AvoidsPattern PatternPerm.perm213) (p : Fin (n - (π 0).val)) :
    (headLeftPerm π hπ p).val = (π ⟨p.val + 1, by omega⟩).val - ((π 0).val + 1) := by rfl

/-- Right block `R` in the head decomposition `π = p_1 L R` of a `213`-avoiding permutation. -/
def headRightPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hπ : π.AvoidsPattern PatternPerm.perm213) : Equiv.Perm (Fin (π 0).val) :=
  let v := (π 0).val; let ℓ := n - v
  have hb : ∀ q : Fin v, (π ⟨ℓ + 1 + q.val, by have := q.isLt; omega⟩).val < v := fun q ↦
    lt_head_of_sub_lt hπ (by dsimp [ℓ]; omega)
  have hi : ∀ y : Fin v, ℓ < (π.symm ⟨y.val, by have := y.isLt; omega⟩).val := fun y ↦ by
    let x := π.symm ⟨y.val, by have := y.isLt; omega⟩
    have hx : (π x).val = y.val := congrArg Fin.val (π.apply_symm_apply _)
    by_contra hle; rcases Nat.eq_zero_or_pos x.val with hx0 | hxpos
    · have : x = 0 := Fin.ext hx0; rw [this] at hx; dsimp [v] at hx; omega
    · have hgt := head_lt_of_le_sub hπ hxpos (not_lt.mp hle); change v < (π x).val at hgt; omega
  { toFun := fun q ↦ ⟨(π ⟨ℓ + 1 + q.val, by have := q.isLt; omega⟩).val, hb q⟩
    invFun := fun y ↦ ⟨(π.symm ⟨y.val, by have := y.isLt; omega⟩).val - (ℓ + 1), by
      have := hi y; have := (π.symm ⟨y.val, by have := y.isLt; omega⟩).isLt; omega⟩
    left_inv := fun q ↦ Fin.ext <| by
      have h := congrArg Fin.val (π.symm_apply_eq.mpr
        (Fin.ext (show (⟨(π ⟨ℓ + 1 + q.val, by have := q.isLt; omega⟩).val,
          by have := (π ⟨ℓ + 1 + q.val, by have := q.isLt; omega⟩).isLt; omega⟩ :
          Fin (n + 1)).val = (π ⟨ℓ + 1 + q.val, by have := q.isLt; omega⟩).val by rfl)))
      dsimp at h ⊢; omega
    right_inv := fun y ↦ Fin.ext <| by
      have hy := hi y
      have h1 : (⟨ℓ + 1 + ((π.symm ⟨y.val, by have := y.isLt; omega⟩).val - (ℓ + 1)),
          by have := (π.symm ⟨y.val, by have := y.isLt; omega⟩).isLt; omega⟩ :
          Fin (n + 1)) = π.symm ⟨y.val, by have := y.isLt; omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h := congrArg Fin.val ((congrArg π h1).trans (π.apply_symm_apply _))
      dsimp at h ⊢; exact h }

@[simp, grind =] theorem val_headRightPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hπ : π.AvoidsPattern PatternPerm.perm213) (q : Fin (π 0).val) :
    (headRightPerm π hπ q).val =
      (π ⟨n - (π 0).val + 1 + q.val, by have := q.isLt; omega⟩).val := by rfl

/-- `headLeftPerm π hπ` preserves strict relative value order on the left block. -/
theorem headLeftPerm_lt_iff {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hπ : π.AvoidsPattern PatternPerm.perm213) (x y : Fin (n - (π 0).val)) :
    headLeftPerm π hπ x < headLeftPerm π hπ y ↔
      π ⟨x.val + 1, by omega⟩ < π ⟨y.val + 1, by omega⟩ := by
  have hx := head_lt_of_le_sub hπ (p := ⟨x.val + 1, by omega⟩) (Nat.succ_pos _) x.isLt
  have hy := head_lt_of_le_sub hπ (p := ⟨y.val + 1, by omega⟩) (Nat.succ_pos _) y.isLt
  rw [Fin.lt_def, Fin.lt_def, val_headLeftPerm, val_headLeftPerm]
  change (π 0).val < (π ⟨x.val + 1, _⟩).val at hx
  change (π 0).val < (π ⟨y.val + 1, _⟩).val at hy; omega

/-- `headLeftPerm π hπ` preserves immediate value-predecessor relations on the left block. -/
theorem headLeftPerm_pred_iff {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hπ : π.AvoidsPattern PatternPerm.perm213) (x y : Fin (n - (π 0).val)) :
    (headLeftPerm π hπ x : ℕ) + 1 = (headLeftPerm π hπ y : ℕ) ↔
      (π ⟨x.val + 1, by omega⟩ : ℕ) + 1 = (π ⟨y.val + 1, by omega⟩ : ℕ) := by
  have hx := head_lt_of_le_sub hπ (p := ⟨x.val + 1, by omega⟩) (Nat.succ_pos _) x.isLt
  have hy := head_lt_of_le_sub hπ (p := ⟨y.val + 1, by omega⟩) (Nat.succ_pos _) y.isLt
  rw [val_headLeftPerm, val_headLeftPerm]
  change (π 0).val < (π ⟨x.val + 1, _⟩).val at hx
  change (π 0).val < (π ⟨y.val + 1, _⟩).val at hy; omega

theorem headLeftPerm_avoids {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hπ : π.AvoidsPattern PatternPerm.perm213) :
    (headLeftPerm π hπ).AvoidsPattern PatternPerm.perm213 := by
  rw [Equiv.Perm.avoidsPattern_perm213_iff]; intro p q r hpq hqr ⟨hqp, hpr⟩
  rw [headLeftPerm_lt_iff] at hqp hpr
  exact (Equiv.Perm.avoidsPattern_perm213_iff π).mp hπ
    ⟨p.val + 1, by omega⟩ ⟨q.val + 1, by omega⟩ ⟨r.val + 1, by omega⟩
    (Fin.lt_def.mpr (Nat.succ_lt_succ hpq)) (Fin.lt_def.mpr (Nat.succ_lt_succ hqr)) ⟨hqp, hpr⟩

theorem headRightPerm_avoids {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hπ : π.AvoidsPattern PatternPerm.perm213) :
    (headRightPerm π hπ).AvoidsPattern PatternPerm.perm213 := by
  rw [Equiv.Perm.avoidsPattern_perm213_iff]; intro p q r hpq hqr ⟨hqp, hpr⟩
  simp only [Fin.lt_def, val_headRightPerm] at hqp hpr
  exact (Equiv.Perm.avoidsPattern_perm213_iff π).mp hπ
    ⟨n - (π 0).val + 1 + p.val, by have := p.isLt; omega⟩
    ⟨n - (π 0).val + 1 + q.val, by have := q.isLt; omega⟩
    ⟨n - (π 0).val + 1 + r.val, by have := r.isLt; omega⟩
    (Fin.lt_def.mpr (by dsimp; have : p.val < q.val := hpq; omega))
    (Fin.lt_def.mpr (by dsimp; have : q.val < r.val := hqr; omega))
    ⟨Fin.lt_def.mpr hqp, Fin.lt_def.mpr hpr⟩

private def headGlueFun {n ℓ v : ℕ} (hℓv : ℓ + v = n) (L : Equiv.Perm (Fin ℓ))
    (R : Equiv.Perm (Fin v)) (x : Fin (n + 1)) : Fin (n + 1) :=
  if hx0 : x.val = 0 then ⟨v, by omega⟩
  else if hxL : x.val ≤ ℓ then ⟨(L ⟨x.val - 1, by omega⟩).val + v + 1, by omega⟩
  else
    let q : Fin v := ⟨x.val - (ℓ + 1), by have := x.isLt; omega⟩
    ⟨(R q).val, by have := (R q).isLt; omega⟩

private def headGlueInv {n ℓ v : ℕ} (hℓv : ℓ + v = n) (L : Equiv.Perm (Fin ℓ))
    (R : Equiv.Perm (Fin v)) (y : Fin (n + 1)) : Fin (n + 1) :=
  if hy0 : y.val = v then ⟨0, by omega⟩
  else if hyL : y.val < v then ⟨ℓ + 1 + (R.symm ⟨y.val, hyL⟩).val, by omega⟩
  else ⟨1 + (L.symm ⟨y.val - (v + 1), by have := y.isLt; omega⟩).val, by omega⟩

/-- Glue `L : Equiv.Perm (Fin ℓ)` and `R : Equiv.Perm (Fin v)` into `Equiv.Perm (Fin (n + 1))`
via the head decomposition `p_1 L R` with `p_1 = v`. -/
def headGlueCast {n ℓ v : ℕ} (hℓv : ℓ + v = n) (L : Equiv.Perm (Fin ℓ))
    (R : Equiv.Perm (Fin v)) : Equiv.Perm (Fin (n + 1)) where
  toFun := headGlueFun hℓv L R
  invFun := headGlueInv hℓv L R
  left_inv x := Fin.ext <| by
    by_cases hx0 : x.val = 0
    · dsimp [headGlueFun, headGlueInv]; rw [dite_eq_left hx0, dite_eq_left rfl]; exact hx0.symm
    · by_cases hxL : x.val ≤ ℓ
      · have hto : (headGlueFun hℓv L R x).val = (L ⟨x.val - 1, by omega⟩).val + v + 1 := by
          dsimp [headGlueFun]; rw [dite_eq_right hx0, dite_eq_left hxL]
        dsimp [headGlueInv]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        have ha := congrArg Fin.val (L.symm_apply_eq.mpr (Fin.ext (show
          (⟨(headGlueFun hℓv L R x).val - (v + 1),
            by have := (headGlueFun hℓv L R x).isLt; omega⟩ : Fin ℓ).val =
          (L ⟨x.val - 1, by omega⟩).val by dsimp; omega)))
        dsimp at ha ⊢; omega
      · have hto : (headGlueFun hℓv L R x).val =
            (R ⟨x.val - (ℓ + 1), by have := x.isLt; omega⟩).val := by
          dsimp [headGlueFun]; rw [dite_eq_right hx0, dite_eq_right hxL]
        have hltv : (headGlueFun hℓv L R x).val < v := hto ▸ (R _).isLt
        dsimp [headGlueInv]; rw [dite_eq_right hltv.ne, dite_eq_left hltv]
        have hb := congrArg Fin.val (R.symm_apply_eq.mpr
          (show (⟨(headGlueFun hℓv L R x).val, hltv⟩ : Fin v) =
            R ⟨x.val - (ℓ + 1), by have := x.isLt; omega⟩ from Fin.ext hto))
        dsimp at hb ⊢; omega
  right_inv y := Fin.ext <| by
    by_cases hy0 : y.val = v
    · dsimp [headGlueInv, headGlueFun]
      rw [dite_eq_left hy0, dite_eq_left (Fin.val_zero _)]; exact hy0.symm
    · by_cases hyL : y.val < v
      · have hinv : (headGlueInv hℓv L R y).val = ℓ + 1 + (R.symm ⟨y.val, hyL⟩).val := by
          dsimp [headGlueInv]; rw [dite_eq_right hy0, dite_eq_left hyL]
        dsimp [headGlueFun]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        have h1 : (⟨(headGlueInv hℓv L R y).val - (ℓ + 1),
            by have := (headGlueInv hℓv L R y).isLt; omega⟩ : Fin v) =
            R.symm ⟨y.val, hyL⟩ := Fin.ext (by dsimp; omega)
        have hb := congrArg Fin.val ((congrArg R h1).trans (R.apply_symm_apply _))
        dsimp at hb ⊢; exact hb
      · have hinv : (headGlueInv hℓv L R y).val =
            1 + (L.symm ⟨y.val - (v + 1), by have := y.isLt; omega⟩).val := by
          dsimp [headGlueInv]; rw [dite_eq_right hy0, dite_eq_right hyL]
        have hleL : (headGlueInv hℓv L R y).val ≤ ℓ := by
          rw [hinv]; have := (L.symm ⟨y.val - (v + 1), by have := y.isLt; omega⟩).isLt; omega
        dsimp [headGlueFun]; rw [dite_eq_right (by omega), dite_eq_left hleL]
        have h1 : (⟨(headGlueInv hℓv L R y).val - 1, by omega⟩ : Fin ℓ) =
            L.symm ⟨y.val - (v + 1), by have := y.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        have ha := congrArg Fin.val ((congrArg L h1).trans (L.apply_symm_apply _))
        dsimp at ha ⊢; omega

@[simp, grind =] theorem val_headGlueCast_zero {n ℓ v : ℕ} (hℓv : ℓ + v = n)
    (L : Equiv.Perm (Fin ℓ)) (R : Equiv.Perm (Fin v)) :
    (headGlueCast hℓv L R 0).val = v := by rfl

@[simp, grind =] theorem val_headGlueCast_left {n ℓ v : ℕ} (hℓv : ℓ + v = n)
    (L : Equiv.Perm (Fin ℓ)) (R : Equiv.Perm (Fin v)) {x : Fin (n + 1)}
    (hx0 : 0 < x.val) (hxL : x.val ≤ ℓ) :
    (headGlueCast hℓv L R x).val = (L ⟨x.val - 1, by omega⟩).val + v + 1 := by
  change (headGlueFun hℓv L R x).val = _; dsimp [headGlueFun]
  rw [dite_eq_right hx0.ne', dite_eq_left hxL]

@[simp, grind =] theorem val_headGlueCast_right {n ℓ v : ℕ} (hℓv : ℓ + v = n)
    (L : Equiv.Perm (Fin ℓ)) (R : Equiv.Perm (Fin v)) {x : Fin (n + 1)} (hx : ℓ < x.val) :
    (headGlueCast hℓv L R x).val = (R ⟨x.val - (ℓ + 1), by have := x.isLt; omega⟩).val := by
  change (headGlueFun hℓv L R x).val = _; dsimp [headGlueFun]
  rw [dite_eq_right (by omega), dite_eq_right (not_le.mpr hx)]

theorem avoidsPattern_perm213_headGlueCast {n ℓ v : ℕ} (hℓv : ℓ + v = n)
    (L : Equiv.Perm (Fin ℓ)) (R : Equiv.Perm (Fin v)) :
    (headGlueCast hℓv L R).AvoidsPattern PatternPerm.perm213 ↔
      L.AvoidsPattern PatternPerm.perm213 ∧ R.AvoidsPattern PatternPerm.perm213 := by
  simp only [Equiv.Perm.avoidsPattern_perm213_iff]
  have hL_lt : ∀ a b : Fin ℓ, headGlueCast hℓv L R ⟨a.val + 1, by omega⟩ <
      headGlueCast hℓv L R ⟨b.val + 1, by omega⟩ ↔ L a < L b := fun a b ↦ by
    rw [Fin.lt_def, val_headGlueCast_left hℓv L R (x := ⟨a.val + 1, by omega⟩)
        (Nat.succ_pos _) a.isLt,
      val_headGlueCast_left hℓv L R (x := ⟨b.val + 1, by omega⟩) (Nat.succ_pos _) b.isLt,
      Fin.lt_def,
      show (⟨(⟨a.val + 1, by omega⟩ : Fin (n + 1)).val - 1, by dsimp; omega⟩ : Fin ℓ) = a from
        Fin.ext (by simp),
      show (⟨(⟨b.val + 1, by omega⟩ : Fin (n + 1)).val - 1, by dsimp; omega⟩ : Fin ℓ) = b from
        Fin.ext (by simp)]
    omega
  have hR_lt : ∀ a b : Fin v, headGlueCast hℓv L R ⟨ℓ + 1 + a.val, by have := a.isLt; omega⟩ <
      headGlueCast hℓv L R ⟨ℓ + 1 + b.val, by have := b.isLt; omega⟩ ↔ R a < R b := fun a b ↦ by
    simp only [Fin.lt_def, val_headGlueCast_right hℓv L R
        (x := ⟨ℓ + 1 + a.val, by have := a.isLt; omega⟩) (by dsimp; omega),
      val_headGlueCast_right hℓv L R
        (x := ⟨ℓ + 1 + b.val, by have := b.isLt; omega⟩) (by dsimp; omega),
      Nat.add_sub_cancel_left, Fin.eta]
  refine ⟨fun h ↦ ⟨fun p q r hpq hqr ⟨hqp, hpr⟩ ↦
      h ⟨p.val + 1, by omega⟩ ⟨q.val + 1, by omega⟩ ⟨r.val + 1, by omega⟩
        (Fin.lt_def.mpr (Nat.succ_lt_succ hpq)) (Fin.lt_def.mpr (Nat.succ_lt_succ hqr))
        ⟨(hL_lt q p).mpr hqp, (hL_lt p r).mpr hpr⟩,
    fun p q r hpq hqr ⟨hqp, hpr⟩ ↦
      h ⟨ℓ + 1 + p.val, by have := p.isLt; omega⟩ ⟨ℓ + 1 + q.val, by have := q.isLt; omega⟩
        ⟨ℓ + 1 + r.val, by have := r.isLt; omega⟩
        (Fin.lt_def.mpr (by dsimp; have : p.val < q.val := hpq; omega))
        (Fin.lt_def.mpr (by dsimp; have : q.val < r.val := hqr; omega))
        ⟨(hR_lt q p).mpr hqp, (hR_lt p r).mpr hpr⟩⟩, fun ⟨hL, hR⟩ p q r hpq hqr ⟨hqp, hpr⟩ ↦ ?_⟩
  have hq0 : 0 < q.val := lt_of_le_of_lt (Nat.zero_le _) hpq
  have hr0 : 0 < r.val := hq0.trans hqr
  rcases Nat.eq_zero_or_pos p.val with hp0 | hppos
  · have hpv : (headGlueCast hℓv L R p).val = v :=
      (Fin.ext hp0 : p = 0) ▸ val_headGlueCast_zero hℓv L R
    have hq_gt : ℓ < q.val := by_contra fun hle ↦ by
      have := val_headGlueCast_left hℓv L R hq0 (not_lt.mp hle)
      have hlt : (headGlueCast hℓv L R q).val < (headGlueCast hℓv L R p).val := hqp; omega
    have hr_le : r.val ≤ ℓ := by_contra fun hgt ↦ by
      have := val_headGlueCast_right hℓv L R (not_le.mp hgt)
      have := (R ⟨r.val - (ℓ + 1), by have := r.isLt; omega⟩).isLt
      have hlt : (headGlueCast hℓv L R p).val < (headGlueCast hℓv L R r).val := hpr; omega
    have hqr' : q.val < r.val := hqr; omega
  · by_cases hpL : p.val ≤ ℓ
    · by_cases hrL : r.val ≤ ℓ
      · have hqL : q.val ≤ ℓ := (Fin.lt_def.mp hqr).le.trans hrL
        refine hL ⟨p.val - 1, by omega⟩ ⟨q.val - 1, by omega⟩ ⟨r.val - 1, by omega⟩
          (Fin.lt_def.mpr (by dsimp; have : p.val < q.val := hpq; omega))
          (Fin.lt_def.mpr (by dsimp; have : q.val < r.val := hqr; omega)) ⟨?_, ?_⟩
        · simp only [Fin.lt_def, val_headGlueCast_left hℓv L R hq0 hqL,
            val_headGlueCast_left hℓv L R hppos hpL] at hqp; exact Fin.lt_def.mpr (by omega)
        · simp only [Fin.lt_def, val_headGlueCast_left hℓv L R hppos hpL,
            val_headGlueCast_left hℓv L R hr0 hrL] at hpr; exact Fin.lt_def.mpr (by omega)
      · have := val_headGlueCast_left hℓv L R hppos hpL
        have := val_headGlueCast_right hℓv L R (not_le.mp hrL)
        have := (R ⟨r.val - (ℓ + 1), by have := r.isLt; omega⟩).isLt
        have hlt : (headGlueCast hℓv L R p).val < (headGlueCast hℓv L R r).val := hpr; omega
    · have hq_gt : ℓ < q.val := lt_of_lt_of_le (not_le.mp hpL) (Fin.lt_def.mp hpq).le
      have hr_gt : ℓ < r.val := hq_gt.trans hqr
      refine hR ⟨p.val - (ℓ + 1), by have := p.isLt; omega⟩
        ⟨q.val - (ℓ + 1), by have := q.isLt; omega⟩
        ⟨r.val - (ℓ + 1), by have := r.isLt; omega⟩
        (Fin.lt_def.mpr (by dsimp; have : p.val < q.val := hpq; have := not_le.mp hpL; omega))
        (Fin.lt_def.mpr (by dsimp; have : q.val < r.val := hqr; omega)) ⟨?_, ?_⟩
      · simp only [Fin.lt_def, val_headGlueCast_right hℓv L R hq_gt,
          val_headGlueCast_right hℓv L R (not_le.mp hpL)] at hqp; exact Fin.lt_def.mpr hqp
      · simp only [Fin.lt_def, val_headGlueCast_right hℓv L R (not_le.mp hpL),
          val_headGlueCast_right hℓv L R hr_gt] at hpr; exact Fin.lt_def.mpr hpr

private lemma head_pair_heq {n : ℕ} {v₁ v₂ : Fin (n + 1)} (hv : v₁ = v₂)
    {L₁ : {π : Equiv.Perm (Fin (n - v₁.val)) // π.AvoidsPattern PatternPerm.perm213}}
    {R₁ : {π : Equiv.Perm (Fin v₁.val) // π.AvoidsPattern PatternPerm.perm213}}
    {L₂ : {π : Equiv.Perm (Fin (n - v₂.val)) // π.AvoidsPattern PatternPerm.perm213}}
    {R₂ : {π : Equiv.Perm (Fin v₂.val) // π.AvoidsPattern PatternPerm.perm213}}
    (hL : ∀ i : Fin (n - v₁.val), (L₁.1 i).val = (L₂.1 (i.cast (congrArg (n - ·.val) hv))).val)
    (hR : ∀ j : Fin v₁.val, (R₁.1 j).val = (R₂.1 (j.cast (congrArg Fin.val hv))).val) :
    (⟨L₁, R₁⟩ : {π : Equiv.Perm (Fin (n - v₁.val)) // π.AvoidsPattern PatternPerm.perm213} ×
      {π : Equiv.Perm (Fin v₁.val) // π.AvoidsPattern PatternPerm.perm213}) ≍
    (⟨L₂, R₂⟩ : {π : Equiv.Perm (Fin (n - v₂.val)) // π.AvoidsPattern PatternPerm.perm213} ×
      {π : Equiv.Perm (Fin v₂.val) // π.AvoidsPattern PatternPerm.perm213}) := by
  subst hv
  exact heq_of_eq (Prod.ext (Subtype.ext (Equiv.ext fun i ↦ Fin.ext (hL i)))
    (Subtype.ext (Equiv.ext fun j ↦ Fin.ext (hR j))))

/-- Head decomposition equivalence `π ↦ (π 0, L, R)` on `213`-avoiding permutations of length
`n + 1` (`mda.tex:2958-2964`). -/
def headDecompEquiv (n : ℕ) :
    {π : Equiv.Perm (Fin (n + 1)) // π.AvoidsPattern PatternPerm.perm213} ≃
      Σ v : Fin (n + 1),
        {L : Equiv.Perm (Fin (n - v.val)) // L.AvoidsPattern PatternPerm.perm213} ×
        {R : Equiv.Perm (Fin v.val) // R.AvoidsPattern PatternPerm.perm213} where
  toFun π :=
    ⟨π.1 0, ⟨headLeftPerm π.1 π.2, headLeftPerm_avoids π.1 π.2⟩,
      ⟨headRightPerm π.1 π.2, headRightPerm_avoids π.1 π.2⟩⟩
  invFun p :=
    ⟨headGlueCast (Nat.sub_add_cancel (Nat.le_of_lt_succ p.1.isLt)) p.2.1.1 p.2.2.1,
      (avoidsPattern_perm213_headGlueCast _ p.2.1.1 p.2.2.1).mpr ⟨p.2.1.2, p.2.2.2⟩⟩
  left_inv π := Subtype.ext <| Equiv.ext fun x ↦ Fin.ext <| by
    let v := (π.1 0).val
    let hℓv : n - v + v = n := Nat.sub_add_cancel (Nat.le_of_lt_succ (π.1 0).isLt)
    change (headGlueCast hℓv (headLeftPerm π.1 π.2) (headRightPerm π.1 π.2) x).val = (π.1 x).val
    rcases Nat.eq_zero_or_pos x.val with hx0 | hxpos
    · rw [show x = 0 from Fin.ext hx0, val_headGlueCast_zero]
    · by_cases hxL : x.val ≤ n - v
      · rw [val_headGlueCast_left hℓv _ _ hxpos hxL, val_headLeftPerm]
        have hb := head_lt_of_le_sub π.2 hxpos hxL
        rw [show (⟨x.val - 1 + 1, by omega⟩ : Fin (n + 1)) = x from Fin.ext (by dsimp; omega)]
        change (π.1 x).val - (v + 1) + v + 1 = (π.1 x).val; omega
      · rw [val_headGlueCast_right hℓv _ _ (not_le.mp hxL), val_headRightPerm,
          show (⟨n - v + 1 + (x.val - (n - v + 1)), by have := x.isLt; omega⟩ :
            Fin (n + 1)) = x from Fin.ext (by dsimp; omega)]
  right_inv p := by
    rcases p with ⟨v, L, R⟩
    let hℓv : n - v.val + v.val = n := Nat.sub_add_cancel (Nat.le_of_lt_succ v.isLt)
    let π := headGlueCast hℓv L.1 R.1
    have hv : π 0 = v := Fin.ext (val_headGlueCast_zero hℓv L.1 R.1)
    have hvv : (π 0).val = v.val := congrArg Fin.val hv
    refine Sigma.ext hv (head_pair_heq hv (fun i ↦ ?_) (fun j ↦ ?_))
    · dsimp only
      have hi : i.val < n - v.val := by rw [← hvv]; exact i.isLt
      rw [val_headLeftPerm, val_headGlueCast_left hℓv L.1 R.1 (x := ⟨i.val + 1, by omega⟩)
        (Nat.succ_pos _) (Nat.succ_le_of_lt hi),
        show L.1 ⟨i.val + 1 - 1, by omega⟩ = L.1 (i.cast (congrArg (n - ·.val) hv)) from
          congrArg L.1 (Fin.ext rfl)]
      have hz : ((headGlueCast hℓv L.1 R.1) 0).val = v.val := hvv
      have := (L.1 (i.cast (congrArg (n - ·.val) hv))).isLt; omega
    · dsimp only
      have hj : j.val < v.val := by rw [← hvv]; exact j.isLt
      have hj' : j.val < (π 0).val := j.isLt
      have hvn : (π 0).val ≤ n := Nat.le_of_lt_succ (π 0).isLt
      rw [val_headRightPerm, val_headGlueCast_right hℓv L.1 R.1
        (x := ⟨n - (π 0).val + 1 + j.val, by omega⟩) (by dsimp; omega),
        show (⟨n - (π 0).val + 1 + j.val - (n - v.val + 1), by omega⟩ : Fin v.val) =
          j.cast (congrArg Fin.val hv) from Fin.ext (by dsimp; omega)]

/-! ### Standard bijection $\phi : \mathfrak{S}_n(213) \simeq \mathrm{Dyck}_n$ -/

private def perm213ToDyck :
    ∀ (n : ℕ), {π : Equiv.Perm (Fin n) // π.AvoidsPattern PatternPerm.perm213} →
      {ρ : DyckWord // ρ.semilength = n}
  | 0, _ => ⟨0, rfl⟩
  | m + 1, ⟨π, hπ⟩ =>
    let v := (π 0).val; let ℓ := m - v
    have hℓ : ℓ < m + 1 := Nat.lt_succ_of_le (Nat.sub_le m v)
    have hv : v < m + 1 := (π 0).isLt
    let ρL := perm213ToDyck ℓ ⟨headLeftPerm π hπ, headLeftPerm_avoids π hπ⟩
    let ρR := perm213ToDyck v ⟨headRightPerm π hπ, headRightPerm_avoids π hπ⟩
    ⟨ρL.1.nest + ρR.1, by
      rw [DyckWord.semilength_add, DyckWord.semilength_nest, ρL.2, ρR.2]
      have hvm : v ≤ m := Nat.lt_succ_iff.mp hv; omega⟩
termination_by n => n

private def dyckToPerm213 :
    ∀ (n : ℕ), {ρ : DyckWord // ρ.semilength = n} →
      {π : Equiv.Perm (Fin n) // π.AvoidsPattern PatternPerm.perm213}
  | 0, _ => ⟨1, Equiv.Perm.avoidsPattern_zero 1 PatternPerm.perm213⟩
  | m + 1, ⟨ρ, hρ⟩ =>
    have hne : ρ ≠ 0 := fun h0 ↦ by rw [h0, DyckWord.semilength_zero] at hρ; omega
    have hL_lt : ρ.insidePart.semilength < m + 1 := hρ ▸ DyckWord.semilength_insidePart_lt hne
    have hR_lt : ρ.outsidePart.semilength < m + 1 := hρ ▸ DyckWord.semilength_outsidePart_lt hne
    have hsum : ρ.insidePart.semilength + ρ.outsidePart.semilength = m := by
      have h := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hne; omega
    let L := dyckToPerm213 ρ.insidePart.semilength ⟨ρ.insidePart, rfl⟩
    let R := dyckToPerm213 ρ.outsidePart.semilength ⟨ρ.outsidePart, rfl⟩
    ⟨headGlueCast hsum L.1 R.1,
      (avoidsPattern_perm213_headGlueCast hsum L.1 R.1).mpr ⟨L.2, R.2⟩⟩
termination_by n => n

private lemma perm213ToDyck_congr {a b : ℕ} (h : a = b)
    (x : {π : Equiv.Perm (Fin a) // π.AvoidsPattern PatternPerm.perm213})
    (y : {π : Equiv.Perm (Fin b) // π.AvoidsPattern PatternPerm.perm213})
    (hxy : castPerm h x.1 = y.1) : (perm213ToDyck a x).1 = (perm213ToDyck b y).1 := by
  subst h; congr; exact Subtype.ext hxy

private lemma dyckToPerm213_congr {a b : ℕ} (h : a = b)
    (x : {ρ : DyckWord // ρ.semilength = a}) (y : {ρ : DyckWord // ρ.semilength = b})
    (hxy : x.1 = y.1) : castPerm h (dyckToPerm213 a x).1 = (dyckToPerm213 b y).1 := by
  subst h; congr; exact Subtype.ext hxy

private lemma headGlueCast_congr {n ℓ₁ v₁ ℓ₂ v₂ : ℕ} (h₁ : ℓ₁ + v₁ = n) (h₂ : ℓ₂ + v₂ = n)
    (hℓ : ℓ₁ = ℓ₂) (hv : v₁ = v₂) {L₁ : Equiv.Perm (Fin ℓ₁)} {L₂ : Equiv.Perm (Fin ℓ₂)}
    {R₁ : Equiv.Perm (Fin v₁)} {R₂ : Equiv.Perm (Fin v₂)}
    (hL : castPerm hℓ L₁ = L₂) (hR : castPerm hv R₁ = R₂) :
    headGlueCast h₁ L₁ R₁ = headGlueCast h₂ L₂ R₂ := by
  subst hℓ; subst hv; rw [castPerm_rfl] at hL hR; subst hL; subst hR; rfl

private lemma dyckToPerm213_perm213ToDyck (n : ℕ)
    (x : {π : Equiv.Perm (Fin n) // π.AvoidsPattern PatternPerm.perm213}) :
    dyckToPerm213 n (perm213ToDyck n x) = x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · exact Subtype.ext (Equiv.ext fun i ↦ i.elim0)
    · rcases x with ⟨π, hπ⟩
      let v := (π 0).val; let ℓ := m - v
      have hℓ : ℓ < m + 1 := Nat.lt_succ_of_le (Nat.sub_le m v); have hv : v < m + 1 := (π 0).isLt
      let L : {α : Equiv.Perm (Fin ℓ) // α.AvoidsPattern PatternPerm.perm213} :=
        ⟨headLeftPerm π hπ, headLeftPerm_avoids π hπ⟩
      let R : {β : Equiv.Perm (Fin v) // β.AvoidsPattern PatternPerm.perm213} :=
        ⟨headRightPerm π hπ, headRightPerm_avoids π hπ⟩
      let ρL := perm213ToDyck ℓ L; let ρR := perm213ToDyck v R
      have hρ_eq : (perm213ToDyck (m + 1) ⟨π, hπ⟩).1 = ρL.1.nest + ρR.1 := by rw [perm213ToDyck]
      have hin : (ρL.1.nest + ρR.1).insidePart = ρL.1 := by
        rw [DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest]
      have hout : (ρL.1.nest + ρR.1).outsidePart = ρR.1 := by
        rw [DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest, zero_add]
      have hℓ_eq : (ρL.1.nest + ρR.1).insidePart.semilength = ℓ := by rw [hin, ρL.2]
      have hv_eq : (ρL.1.nest + ρR.1).outsidePart.semilength = v := by rw [hout, ρR.2]
      have hsum : (ρL.1.nest + ρR.1).insidePart.semilength +
          (ρL.1.nest + ρR.1).outsidePart.semilength = m := by
        rw [hℓ_eq, hv_eq]; exact Nat.sub_add_cancel (Nat.le_of_lt_succ hv)
      have hL_rec := dyckToPerm213_congr hℓ_eq ⟨_, rfl⟩ ρL hin
      have hR_rec := dyckToPerm213_congr hv_eq ⟨_, rfl⟩ ρR hout
      rw [congrArg Subtype.val (ih ℓ hℓ L)] at hL_rec
      rw [congrArg Subtype.val (ih v hv R)] at hR_rec
      have hrec : (dyckToPerm213 (m + 1) (perm213ToDyck (m + 1) ⟨π, hπ⟩)).1 =
          (dyckToPerm213 (m + 1)
            ⟨ρL.1.nest + ρR.1, hρ_eq ▸ (perm213ToDyck (m + 1) ⟨π, hπ⟩).2⟩).1 :=
        congrArg (fun d ↦ (dyckToPerm213 (m + 1) d).1) (Subtype.ext hρ_eq)
      apply Subtype.ext; rw [hrec, dyckToPerm213]
      exact (headGlueCast_congr hsum (Nat.sub_add_cancel (Nat.le_of_lt_succ hv))
        hℓ_eq hv_eq hL_rec hR_rec).trans
        (congrArg Subtype.val ((headDecompEquiv m).left_inv ⟨π, hπ⟩))

private lemma perm213ToDyck_dyckToPerm213 (n : ℕ) (y : {ρ : DyckWord // ρ.semilength = n}) :
    perm213ToDyck n (dyckToPerm213 n y) = y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rcases y with ⟨ρ, hρ⟩; apply Subtype.ext; rw [perm213ToDyck]; apply DyckWord.ext
      exact (List.length_eq_zero_iff.mp
        (by rw [← DyckWord.two_mul_semilength_eq_length, hρ])).symm
    · rcases y with ⟨ρ, hρ⟩
      have hne : ρ ≠ 0 := fun h0 ↦ by rw [h0, DyckWord.semilength_zero] at hρ; omega
      have hL_lt : ρ.insidePart.semilength < m + 1 := hρ ▸ DyckWord.semilength_insidePart_lt hne
      have hR_lt : ρ.outsidePart.semilength < m + 1 := hρ ▸ DyckWord.semilength_outsidePart_lt hne
      have hsum : ρ.insidePart.semilength + ρ.outsidePart.semilength = m := by
        have h := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hne; omega
      let L := dyckToPerm213 ρ.insidePart.semilength ⟨ρ.insidePart, rfl⟩
      let R := dyckToPerm213 ρ.outsidePart.semilength ⟨ρ.outsidePart, rfl⟩
      let π := headGlueCast hsum L.1 R.1
      have hπ : π.AvoidsPattern PatternPerm.perm213 :=
        (avoidsPattern_perm213_headGlueCast hsum L.1 R.1).mpr ⟨L.2, R.2⟩
      have h0v : (π 0).val = ρ.outsidePart.semilength := val_headGlueCast_zero hsum L.1 R.1
      have hℓv : m - (π 0).val = ρ.insidePart.semilength := by rw [h0v]; omega
      have hL_eq : castPerm hℓv (headLeftPerm π hπ) = L.1 := Equiv.ext fun i ↦ Fin.ext <| by
        rw [val_castPerm, val_headLeftPerm,
          val_headGlueCast_left hsum L.1 R.1 (Nat.succ_pos _) (by dsimp; omega)]
        rw [show (⟨i.val + 1 - 1, by omega⟩ : Fin ρ.insidePart.semilength) = i from Fin.ext rfl,
          h0v]; omega
      have hR_eq : castPerm h0v (headRightPerm π hπ) = R.1 := Equiv.ext fun j ↦ Fin.ext <| by
        rw [val_castPerm, val_headRightPerm,
          val_headGlueCast_right hsum L.1 R.1 (by dsimp; omega)]
        exact congrArg (fun t ↦ (R.1 t).val) (Fin.ext (by dsimp; omega))
      have hdyck : dyckToPerm213 (m + 1) ⟨ρ, hρ⟩ = ⟨π, hπ⟩ := Subtype.ext (by rw [dyckToPerm213])
      apply Subtype.ext; rw [hdyck, perm213ToDyck]; dsimp only
      rw [perm213ToDyck_congr hℓv _ L hL_eq, perm213ToDyck_congr h0v _ R hR_eq,
        congrArg Subtype.val (ih ρ.insidePart.semilength hL_lt ⟨ρ.insidePart, rfl⟩),
        congrArg Subtype.val (ih ρ.outsidePart.semilength hR_lt ⟨ρ.outsidePart, rfl⟩),
        DyckWord.nest_insidePart_add_outsidePart hne]

/-- Standard bijection $\phi : \mathfrak{S}_n(213) \simeq \mathrm{Dyck}_n$
(`mda.tex:2955-2972`). -/
def phiEquiv (n : ℕ) :
    {π : Equiv.Perm (Fin n) // π.AvoidsPattern PatternPerm.perm213} ≃
      {ρ : DyckWord // ρ.semilength = n} where
  toFun := perm213ToDyck n
  invFun := dyckToPerm213 n
  left_inv := dyckToPerm213_perm213ToDyck n
  right_inv := perm213ToDyck_dyckToPerm213 n

@[simp] theorem phiEquiv_zero
    (x : {π : Equiv.Perm (Fin 0) // π.AvoidsPattern PatternPerm.perm213}) :
    (phiEquiv 0 x).1 = 0 := by
  change (perm213ToDyck 0 x).1 = 0; rw [perm213ToDyck]

theorem phiEquiv_succ {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (hπ : π.AvoidsPattern PatternPerm.perm213) :
    (phiEquiv (m + 1) ⟨π, hπ⟩).1 =
      (phiEquiv (m - (π 0).val) ⟨headLeftPerm π hπ, headLeftPerm_avoids π hπ⟩).1.nest +
        (phiEquiv (π 0).val ⟨headRightPerm π hπ, headRightPerm_avoids π hπ⟩).1 := by
  change (perm213ToDyck (m + 1) ⟨π, hπ⟩).1 = _; rw [perm213ToDyck]; rfl

end Papers.arxiv_2406_12610
