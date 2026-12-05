module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Ramsay, "Proving the 5-Engel identity
   in the 2-generator group of exponent four", arXiv:2401.13859,
   https://arxiv.org/abs/2401.13859. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2401_13859.ReducedBracelets

/-!
# Burnside/Möbius Counts and Table 1 Base Word Counts

This module continues the formalization of Section 2 of Colin Ramsay, "Proving the 5-Engel
identity in the 2-generator group of exponent four" (`arXiv:2401.13859`), establishing:
1. the exact closed-form count $(2d - 1)^m + d + (d - 1)(-1)^m$ of cyclically reduced words of
   length $m \ge 1$ over a $d$-letter generating set,
2. Burnside's orbit-counting formula and Möbius inversion for `ReducedBracelet` and
   `LyndonBracelet`, and
3. all 20 exact base word counts in Table 1 (`\label{tab2}`) for $d = 2$ and $1 \le m \le 10$,
   together with the cumulative Lyndon word sums $17$ (up to length 4) and $41$ (up to length 5).

## Main declarations

- `FreeGroup.card_cycRedWord_fin`, `FreeGroup.card_cycRedWord_fin_two`: exact closed-form word
  counts for `CycRedWord (Fin d) m` and `CycRedWord (Fin 2) m`.
- `FreeGroup.fixedRotateEquivCycRedWord`: bijection between rotation-fixed cyclically reduced
  words of length $m$ and cyclically reduced words of length $\gcd(k, m)$.
- `FreeGroup.length_mul_card_reducedNecklace`,
  `FreeGroup.two_mul_length_mul_card_reducedBracelet`,
  `FreeGroup.two_mul_length_mul_card_reducedBracelet_fin`: Burnside totient formulas.
- `FreeGroup.two_mul_length_mul_card_lyndonBracelet`,
  `FreeGroup.two_mul_length_mul_card_lyndonBracelet_fin`: Möbius-inversion formulas for Lyndon
  bracelets.
- `FreeGroup.card_reducedBracelet_fin_two_one` .. `FreeGroup.card_reducedBracelet_fin_two_ten`,
  `FreeGroup.card_lyndonBracelet_fin_two_one` .. `FreeGroup.card_lyndonBracelet_fin_two_ten`,
  `FreeGroup.sum_card_lyndonBracelet_fin_two_Icc_one_four`,
  `FreeGroup.sum_card_lyndonBracelet_fin_two_Icc_one_five`: Table 1 base word counts and sums.

## Source correspondence

Corresponds to `main.tex`:
- Table 1 (`\label{tab2}`, lines 214–222): `FreeGroup.card_reducedBracelet_fin_two_one` through
  `FreeGroup.card_reducedBracelet_fin_two_ten`, `FreeGroup.card_lyndonBracelet_fin_two_one`
  through `FreeGroup.card_lyndonBracelet_fin_two_ten`.
- Section 3 (`main.tex:288, 295`): `FreeGroup.sum_card_lyndonBracelet_fin_two_Icc_one_four` (17)
  and `FreeGroup.sum_card_lyndonBracelet_fin_two_Icc_one_five` (41).
-/

public section

namespace Papers.arxiv_2401_13859

namespace FreeGroup

open _root_.FreeGroup

open scoped ArithmeticFunction.Moebius

/-! ### Closed-Form Count of Cyclically Reduced Words -/

section WordCount

private def flipL {d : ℕ} (x : Fin d × Bool) : Fin d × Bool := (x.1, !x.2)

private lemma flipL_ne_self {d : ℕ} (x : Fin d × Bool) : flipL x ≠ x := by
  intro h
  have h2 := congrArg Prod.snd h
  cases hx : x.2 <;> simp [flipL, hx] at h2

private lemma flipL_flipL {d : ℕ} (x : Fin d × Bool) : flipL (flipL x) = x := by
  cases x; simp [flipL]

private lemma flipL_comm {d : ℕ} {a b : Fin d × Bool} : a ≠ flipL b ↔ b ≠ flipL a := by
  constructor <;> intro h heq <;> apply h <;> rw [heq, flipL_flipL]

private lemma letter_rel_iff_ne_flipL {d : ℕ} (a b : Fin d × Bool) :
    (a.1 = b.1 → a.2 = b.2) ↔ b ≠ flipL a := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  constructor
  · intro h hb
    have h2 : a2 = b2 := h (congrArg Prod.fst hb).symm
    cases a2 <;> cases b2 <;> simp_all [flipL]
  · intro h hfst
    cases a2 <;> cases b2 <;> simp_all [flipL]

private abbrev Walk (d : ℕ) (x : Fin d × Bool) (n : ℕ) : Type :=
  { f : Fin (n + 1) → Fin d × Bool // f 0 = x ∧ ∀ i : Fin n, f i.castSucc ≠ flipL (f i.succ) }

private def cycRedWordSuccEquivWalk {d : ℕ} (n : ℕ) :
    CycRedWord (Fin d) (n + 1) ≃
      Σ x : Fin d × Bool, { w : Walk d x n // w.1 (Fin.last n) ≠ flipL x } where
  toFun w :=
    let f : Fin (n + 1) → Fin d × Bool := fun i ↦ w.val[i.1]'(by rw [w.length_eq]; exact i.2)
    have hof : List.ofFn f = w.val := by
      refine List.ext_getElem (by simp [w.length_eq]) fun i hi _ ↦ ?_
      rw [List.getElem_ofFn]
    have hcr : IsCyclicallyReduced (List.ofFn f) := by
      rw [hof]; exact w.isCyclicallyReduced
    have hchain : ∀ i : Fin n, f i.castSucc ≠ flipL (f i.succ) := by
      intro i
      have hch := List.isChain_iff_getElem.mp hcr.isReduced i.1 (by simp [i.2])
      simp only [List.getElem_ofFn] at hch
      exact flipL_comm.mp ((letter_rel_iff_ne_flipL _ _).mp hch)
    have hcy : f (Fin.last n) ≠ flipL (f 0) := by
      have hl : f (Fin.last n) ∈ (List.ofFn f).getLast? := by
        rw [List.getLast?_eq_getElem?, List.length_ofFn, Nat.add_sub_cancel,
          List.getElem?_ofFn, dite_eq_left n.lt_succ_self]
        rfl
      have hh : f 0 ∈ (List.ofFn f).head? := by
        rw [List.head?_eq_getElem?, List.getElem?_ofFn, dite_eq_left (Nat.zero_lt_succ n)]
        rfl
      have hr := hcr.2 _ hl _ hh
      exact (letter_rel_iff_ne_flipL _ _).mp fun hfst ↦ (hr hfst.symm).symm
    ⟨f 0, ⟨⟨f, rfl, hchain⟩, hcy⟩⟩
  invFun p :=
    let L := List.ofFn p.2.1.1
    have hred : _root_.FreeGroup.IsReduced L := by
      rw [_root_.FreeGroup.IsReduced, List.isChain_iff_getElem]
      intro i hi
      simp only [L, List.length_ofFn] at hi
      simp only [L, List.getElem_ofFn]
      have hne := p.2.1.2.2 ⟨i, by omega⟩
      exact (letter_rel_iff_ne_flipL _ _).mpr (flipL_comm.mp hne)
    have hcr : IsCyclicallyReduced L := by
      rw [isCyclicallyReduced_iff]
      refine ⟨hred, fun a ha b hb ↦ ?_⟩
      have ha' : a = p.2.1.1 (Fin.last n) := by
        rw [List.getLast?_eq_getElem?, List.length_ofFn, Nat.add_sub_cancel,
          List.getElem?_ofFn, dite_eq_left n.lt_succ_self] at ha
        exact (Option.some.inj ha).symm
      have hb' : b = p.1 := by
        rw [List.head?_eq_getElem?, List.getElem?_ofFn, dite_eq_left (Nat.zero_lt_succ n)] at hb
        rw [← p.2.1.2.1]
        exact (Option.some.inj hb).symm
      subst ha' hb'
      exact fun hfst ↦ ((letter_rel_iff_ne_flipL p.1 _).mpr p.2.2 hfst.symm).symm
    ⟨L, List.length_ofFn, hcr⟩
  left_inv w := by
    ext1
    refine List.ext_getElem (by simp [w.length_eq]) fun i hi _ ↦ ?_
    rw [List.getElem_ofFn]
  right_inv p := by
    rcases p with ⟨x, ⟨⟨f, hf0, hchain⟩, hcy⟩⟩
    subst hf0
    have hfun : (fun i : Fin (n + 1) ↦ (List.ofFn f)[i.1]'(by rw [List.length_ofFn]; exact i.2)) =
        f := by
      funext i
      rw [List.getElem_ofFn]
    have hmk : ∀ (x₁ : Fin d × Bool) (f₁ : Fin (n + 1) → Fin d × Bool)
        (hx : x₁ = f 0) (hf : f₁ = f) (hf1 : f₁ 0 = x₁)
        (h1 : ∀ i : Fin n, f₁ i.castSucc ≠ flipL (f₁ i.succ))
        (hc1 : f₁ (Fin.last n) ≠ flipL x₁),
        (⟨x₁, ⟨⟨f₁, hf1, h1⟩, hc1⟩⟩ :
          Σ x, { w : Walk d x n // w.1 (Fin.last n) ≠ flipL x }) =
          ⟨f 0, ⟨⟨f, rfl, hchain⟩, hcy⟩⟩ := by
      rintro _ _ rfl rfl _ _ _; rfl
    dsimp only
    exact hmk _ _ (congrFun hfun 0) hfun rfl
      (fun i ↦ by simp only [List.getElem_ofFn]; exact hchain i)
      (by simp only [List.getElem_ofFn]; exact hcy)

private def walkSuccFilterEquiv {d : ℕ} (x : Fin d × Bool) (n : ℕ)
    (Q : Fin d × Bool → Prop) :
    { w : Walk d x (n + 1) // Q (w.1 (Fin.last (n + 1))) } ≃
      Σ u : Walk d x n, { z : Fin d × Bool // z ≠ flipL (u.1 (Fin.last n)) ∧ Q z } where
  toFun w :=
    have h0 : Fin.init w.1.1 0 = x := by
      change w.1.1 (0 : Fin (n + 1)).castSucc = x
      exact w.1.2.1
    have hc : ∀ i : Fin n, Fin.init w.1.1 i.castSucc ≠ flipL (Fin.init w.1.1 i.succ) := by
      intro i
      have hi := w.1.2.2 i.castSucc
      change w.1.1 i.castSucc.castSucc ≠ flipL (w.1.1 i.castSucc.succ) at hi
      rwa [Fin.succ_castSucc] at hi
    have hz : w.1.1 (Fin.last (n + 1)) ≠ flipL (Fin.init w.1.1 (Fin.last n)) := by
      have hlast := w.1.2.2 (Fin.last n)
      rw [Fin.succ_last] at hlast
      exact flipL_comm.mp hlast
    ⟨⟨Fin.init w.1.1, h0, hc⟩, ⟨w.1.1 (Fin.last (n + 1)), hz, w.2⟩⟩
  invFun p :=
    let f : Fin (n + 2) → Fin d × Bool := Fin.snoc (α := fun _ ↦ Fin d × Bool) p.1.1 p.2.1
    have h0 : f 0 = x := by
      dsimp [f]
      rw [Fin.snoc_apply_zero, p.1.2.1]
    have hc : ∀ i : Fin (n + 1), f i.castSucc ≠ flipL (f i.succ) := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · dsimp [f]
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact flipL_comm.mp p.2.2.1
      · intro j
        dsimp [f]
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact p.1.2.2 j
    have hQ : Q (f (Fin.last (n + 1))) := by
      dsimp [f]
      rw [Fin.snoc_last]
      exact p.2.2.2
    ⟨⟨f, h0, hc⟩, hQ⟩
  left_inv w := Subtype.ext (Subtype.ext (Fin.snoc_init_self w.1.1))
  right_inv p := by
    rcases p with ⟨⟨u, hu0, huc⟩, ⟨z, hz, hQ⟩⟩
    have hi : Fin.init (Fin.snoc (α := fun _ ↦ Fin d × Bool) u z) = u :=
      Fin.init_snoc (α := fun _ ↦ Fin d × Bool) z u
    have hl : Fin.snoc (α := fun _ ↦ Fin d × Bool) u z (Fin.last (n + 1)) = z :=
      Fin.snoc_last (α := fun _ ↦ Fin d × Bool) z u
    have hmk : ∀ (u₁ : Fin (n + 1) → Fin d × Bool) (z₁ : Fin d × Bool)
        (_hu : u₁ = u) (_hz : z₁ = z)
        (hu1 : u₁ 0 = x) (hc1 : ∀ i : Fin n, u₁ i.castSucc ≠ flipL (u₁ i.succ))
        (hz1 : z₁ ≠ flipL (u₁ (Fin.last n))) (hq1 : Q z₁),
        (⟨⟨u₁, hu1, hc1⟩, ⟨z₁, hz1, hq1⟩⟩ :
          Σ u : Walk d x n, { z : Fin d × Bool // z ≠ flipL (u.1 (Fin.last n)) ∧ Q z }) =
          ⟨⟨u, hu0, huc⟩, ⟨z, hz, hQ⟩⟩ := by
      rintro _ _ rfl rfl _ _ _ _; rfl
    dsimp only
    refine hmk _ _ hi hl ?_ ?_ ?_ ?_
    · rw [hi]; exact hu0
    · rw [hi]; exact huc
    · rw [hi, hl]; exact hz
    · rw [hl]; exact hQ

private noncomputable def walkCounts {d : ℕ} (x : Fin d × Bool) (n : ℕ) : ℕ × ℕ × ℕ := by
  classical
  exact (
    (Finset.univ.filter fun u : Walk d x n ↦ u.1 (Fin.last n) = x).card,
    (Finset.univ.filter fun u : Walk d x n ↦ u.1 (Fin.last n) = flipL x).card,
    (Finset.univ.filter fun u : Walk d x n ↦
      u.1 (Fin.last n) ≠ x ∧ u.1 (Fin.last n) ≠ flipL x).card
  )

private lemma walkCounts_zero {d : ℕ} (x : Fin d × Bool) :
    walkCounts x 0 = (1, 0, 0) := by
  classical
  have huniq : ∀ u : Walk d x 0, u.1 (Fin.last 0) = x := fun u ↦ u.2.1
  have hcard1 : Fintype.card (Walk d x 0) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ x, rfl, fun i ↦ i.elim0⟩, fun u ↦
      Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i, u.2.1])⟩
  have hf1 : Finset.univ.filter (fun u : Walk d x 0 ↦ u.1 (Fin.last 0) = x) = Finset.univ :=
    Finset.filter_eq_self.mpr fun u _ ↦ huniq u
  have hf2 : Finset.univ.filter (fun u : Walk d x 0 ↦ u.1 (Fin.last 0) = flipL x) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun u _ ↦ by
      rw [huniq u]; exact (flipL_ne_self x).symm
  have hf3 : Finset.univ.filter
      (fun u : Walk d x 0 ↦ u.1 (Fin.last 0) ≠ x ∧ u.1 (Fin.last 0) ≠ flipL x) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun u _ h ↦ h.1 (huniq u)
  rw [walkCounts, hf1, hf2, hf3]
  simp [hcard1]

private lemma sum_walk_partition {d : ℕ} (x : Fin d × Bool) (n : ℕ)
    (g : Fin d × Bool → ℕ) (c1 c2 c3 : ℕ)
    (h1 : g x = c1) (h2 : g (flipL x) = c2) (h3 : ∀ y, y ≠ x → y ≠ flipL x → g y = c3) :
    ∑ u : Walk d x n, g (u.1 (Fin.last n)) =
      c1 * (walkCounts x n).1 + c2 * (walkCounts x n).2.1 + c3 * (walkCounts x n).2.2 := by
  classical
  have hfun : ∀ u : Walk d x n, g (u.1 (Fin.last n)) =
      (if u.1 (Fin.last n) = x then c1 else 0) +
      (if u.1 (Fin.last n) = flipL x then c2 else 0) +
      (if u.1 (Fin.last n) ≠ x ∧ u.1 (Fin.last n) ≠ flipL x then c3 else 0) := by
    intro u
    by_cases hx : u.1 (Fin.last n) = x
    · simp [hx, h1, (flipL_ne_self x).symm]
    · by_cases hfx : u.1 (Fin.last n) = flipL x
      · simp [hfx, h2, flipL_ne_self x]
      · simp [hx, hfx, h3 _ hx hfx]
  simp_rw [hfun, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, walkCounts]
  simp only [mul_comm]

private lemma card_ne_x_ne_flipL {d : ℕ} (x : Fin d × Bool) :
    Fintype.card { z : Fin d × Bool // z ≠ x ∧ z ≠ flipL x } = 2 * d - 2 := by
  classical
  have hpair : (Finset.univ.filter fun z : Fin d × Bool ↦ z = x ∨ z = flipL x).card = 2 := by
    rw [show Finset.univ.filter (fun z : Fin d × Bool ↦ z = x ∨ z = flipL x) = {x, flipL x} by
      ext z; simp]
    exact Finset.card_pair (flipL_ne_self x).symm
  have htot : Fintype.card (Fin d × Bool) = 2 * d := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  rw [Fintype.card_subtype, show Finset.univ.filter (fun z : Fin d × Bool ↦ z ≠ x ∧ z ≠ flipL x) =
      (Finset.univ.filter (fun z : Fin d × Bool ↦ z = x ∨ z = flipL x))ᶜ by
    ext z; simp [not_or]]
  rw [Finset.card_compl, htot, hpair]

private lemma card_ne_threeL {d : ℕ} (x y : Fin d × Bool)
    (hy1 : y ≠ x) (hy2 : y ≠ flipL x) :
    Fintype.card { z : Fin d × Bool // z ≠ flipL y ∧ z ≠ x ∧ z ≠ flipL x } = 2 * d - 3 := by
  classical
  have hfy1 : flipL y ≠ x := fun h ↦ hy2 (by rw [← h, flipL_flipL])
  have hfy2 : flipL y ≠ flipL x := fun h ↦ hy1 (by
    have := congrArg flipL h; simpa [flipL_flipL] using this)
  have hsub : Finset.univ.filter (fun z : Fin d × Bool ↦ z ≠ flipL y ∧ z ≠ x ∧ z ≠ flipL x) =
      Finset.univ.filter (fun z : Fin d × Bool ↦ z ≠ x ∧ z ≠ flipL x) \ {flipL y} := by
    ext z; simp [and_comm]
  have hmem : flipL y ∈ Finset.univ.filter (fun z : Fin d × Bool ↦ z ≠ x ∧ z ≠ flipL x) := by
    simp [hfy1, hfy2]
  rw [Fintype.card_subtype, hsub,
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem),
    Finset.card_singleton, ← Fintype.card_subtype, card_ne_x_ne_flipL x]
  omega

private lemma walkCounts_succ {d : ℕ} (x : Fin d × Bool) (n : ℕ) :
    let S := (walkCounts x n).1
    let P := (walkCounts x n).2.1
    let O := (walkCounts x n).2.2
    ((walkCounts x (n + 1)).1 : ℤ) = (S : ℤ) + (O : ℤ) ∧
    ((walkCounts x (n + 1)).2.1 : ℤ) = (P : ℤ) + (O : ℤ) ∧
    ((walkCounts x (n + 1)).2.2 : ℤ) =
      (2 * (d : ℤ) - 2) * ((S : ℤ) + (P : ℤ)) + (2 * (d : ℤ) - 3) * (O : ℤ) := by
  classical
  have hd_pos : 1 ≤ d := Fin.pos x.1
  have hstep : ∀ Q : Fin d × Bool → Prop, [DecidablePred Q] →
      (Finset.univ.filter fun w : Walk d x (n + 1) ↦ Q (w.1 (Fin.last (n + 1)))).card =
      ∑ u : Walk d x n,
        Fintype.card { z : Fin d × Bool // z ≠ flipL (u.1 (Fin.last n)) ∧ Q z } := by
    intro Q _
    rw [← Fintype.card_subtype, Fintype.card_congr (walkSuccFilterEquiv x n Q), Fintype.card_sigma]
  refine ⟨?_, ?_, ?_⟩
  · have hQ := hstep (· = x)
    have hsum := sum_walk_partition x n
      (fun y ↦ Fintype.card { z : Fin d × Bool // z ≠ flipL y ∧ z = x }) 1 0 1
      (Fintype.card_eq_one_iff.mpr ⟨⟨x, (flipL_ne_self x).symm, rfl⟩,
        fun ⟨z, hz⟩ ↦ Subtype.ext hz.2⟩)
      (Fintype.card_eq_zero_iff.mpr ⟨fun ⟨z, h1, h2⟩ ↦ h1 (by rw [flipL_flipL, h2])⟩)
      (fun y _ hy2 ↦ Fintype.card_eq_one_iff.mpr ⟨⟨x, fun h ↦ hy2 (by
        have := congrArg flipL h; simpa [flipL_flipL] using this.symm), rfl⟩,
        fun ⟨z, hz⟩ ↦ Subtype.ext hz.2⟩)
    simp only [walkCounts] at hQ hsum ⊢
    omega
  · have hQ := hstep (· = flipL x)
    have hsum := sum_walk_partition x n
      (fun y ↦ Fintype.card { z : Fin d × Bool // z ≠ flipL y ∧ z = flipL x }) 0 1 1
      (Fintype.card_eq_zero_iff.mpr ⟨fun ⟨z, h1, h2⟩ ↦ h1 h2⟩)
      (Fintype.card_eq_one_iff.mpr ⟨⟨flipL x, by rw [flipL_flipL]; exact flipL_ne_self x, rfl⟩,
        fun ⟨z, hz⟩ ↦ Subtype.ext hz.2⟩)
      (fun y hy1 _ ↦ Fintype.card_eq_one_iff.mpr ⟨⟨flipL x, fun h ↦ hy1 (by
        have := congrArg flipL h; simpa [flipL_flipL] using this.symm), rfl⟩,
        fun ⟨z, hz⟩ ↦ Subtype.ext hz.2⟩)
    simp only [walkCounts] at hQ hsum ⊢
    omega
  · have hQ := hstep (fun z ↦ z ≠ x ∧ z ≠ flipL x)
    have h1 : Fintype.card { z : Fin d × Bool // z ≠ flipL x ∧ z ≠ x ∧ z ≠ flipL x } =
        2 * d - 2 := by
      rw [← card_ne_x_ne_flipL x]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun z ↦ by tauto)
    have h2 : Fintype.card { z : Fin d × Bool // z ≠ flipL (flipL x) ∧ z ≠ x ∧ z ≠ flipL x } =
        2 * d - 2 := by
      rw [flipL_flipL, ← card_ne_x_ne_flipL x]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun z ↦ by tauto)
    have hsum := sum_walk_partition x n
      (fun y ↦ Fintype.card { z : Fin d × Bool // z ≠ flipL y ∧ z ≠ x ∧ z ≠ flipL x })
      (2 * d - 2) (2 * d - 2) (2 * d - 3) h1 h2 (fun y hy1 hy2 ↦ card_ne_threeL x y hy1 hy2)
    have hO_eq : ((2 * d - 3 : ℕ) : ℤ) * ((walkCounts x n).2.2 : ℤ) =
        (2 * (d : ℤ) - 3) * ((walkCounts x n).2.2 : ℤ) := by
      by_cases hO0 : (walkCounts x n).2.2 = 0
      · simp [hO0]
      · have hne : (Finset.univ.filter
            (fun u : Walk d x n ↦ u.1 (Fin.last n) ≠ x ∧ u.1 (Fin.last n) ≠ flipL x)).Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero hO0)
        obtain ⟨u, hu⟩ := hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hd2 : 2 ≤ d := by
          by_contra hd1
          have hdeq : d = 1 := by omega
          subst hdeq
          have hx0 : x.1 = 0 := Subsingleton.elim _ _
          have hu0 : (u.1 (Fin.last n)).1 = 0 := Subsingleton.elim _ _
          cases hx2 : x.2 <;> cases hu2 : (u.1 (Fin.last n)).2
          · exact hu.1 (Prod.ext (hu0.trans hx0.symm) (hu2.trans hx2.symm))
          · exact hu.2 (Prod.ext (hu0.trans hx0.symm) (by simp [flipL, hx2, hu2]))
          · exact hu.2 (Prod.ext (hu0.trans hx0.symm) (by simp [flipL, hx2, hu2]))
          · exact hu.1 (Prod.ext (hu0.trans hx0.symm) (hu2.trans hx2.symm))
        have hcast3 : ((2 * d - 3 : ℕ) : ℤ) = 2 * (d : ℤ) - 3 := by omega
        rw [hcast3]
    have hcast2 : ((2 * d - 2 : ℕ) : ℤ) = 2 * (d : ℤ) - 2 := by omega
    have hQz := congrArg (Nat.cast (R := ℤ)) (hQ.trans hsum)
    push_cast at hQz
    rw [hcast2, hO_eq] at hQz
    simp only [walkCounts] at hQz ⊢
    linarith

private lemma walkCounts_closed_form {d : ℕ} (x : Fin d × Bool) (n : ℕ) :
    ((walkCounts x n).1 : ℤ) - ((walkCounts x n).2.1 : ℤ) = 1 ∧
    ((walkCounts x n).1 : ℤ) + ((walkCounts x n).2.1 : ℤ) + ((walkCounts x n).2.2 : ℤ) =
      (2 * (d : ℤ) - 1) ^ n ∧
    2 * (d : ℤ) * ((walkCounts x n).2.1 : ℤ) =
      (2 * (d : ℤ) - 1) ^ n - (d : ℤ) + ((d : ℤ) - 1) * (-1 : ℤ) ^ n := by
  induction n with
  | zero =>
    simp [walkCounts_zero]
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨hS, hP, hO⟩ := walkCounts_succ x n
    refine ⟨by linarith, ?_, ?_⟩
    · calc
        ((walkCounts x (n + 1)).1 : ℤ) + ((walkCounts x (n + 1)).2.1 : ℤ) +
            ((walkCounts x (n + 1)).2.2 : ℤ)
          = (2 * (d : ℤ) - 1) * (((walkCounts x n).1 : ℤ) + ((walkCounts x n).2.1 : ℤ) +
              ((walkCounts x n).2.2 : ℤ)) := by rw [hS, hP, hO]; ring
        _ = (2 * (d : ℤ) - 1) ^ (n + 1) := by rw [ih2]; ring
    · have hP' : ((walkCounts x (n + 1)).2.1 : ℤ) =
          (2 * (d : ℤ) - 1) ^ n - 1 - ((walkCounts x n).2.1 : ℤ) := by linarith
      calc
        2 * (d : ℤ) * ((walkCounts x (n + 1)).2.1 : ℤ)
          = 2 * (d : ℤ) * ((2 * (d : ℤ) - 1) ^ n - 1) -
              2 * (d : ℤ) * ((walkCounts x n).2.1 : ℤ) := by rw [hP']; ring
        _ = (2 * (d : ℤ) - 1) ^ (n + 1) - (d : ℤ) + ((d : ℤ) - 1) * (-1 : ℤ) ^ (n + 1) := by
            rw [ih3]; ring

/-- Exact closed-form count of cyclically reduced words of length `m ≥ 1` over a `d`-element
alphabet: `(2d - 1)^m + d + (d - 1)(-1)^m`. -/
theorem card_cycRedWord_fin (d : ℕ) {m : ℕ} (hm : 0 < m) :
    (Fintype.card (CycRedWord (Fin d) m) : ℤ) =
      (2 * (d : ℤ) - 1) ^ m + (d : ℤ) + ((d : ℤ) - 1) * (-1 : ℤ) ^ m := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hemp : IsEmpty (CycRedWord (Fin 0) m) := by
      refine ⟨fun w ↦ ?_⟩
      have hne : w.val ≠ [] := List.ne_nil_of_length_pos (w.length_eq.symm ▸ hm)
      exact (w.val.head hne).1.elim0
    simp [Fintype.card_eq_zero]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hcard : Fintype.card (CycRedWord (Fin d) (n + 1)) =
        ∑ x : Fin d × Bool, Fintype.card { w : Walk d x n // w.1 (Fin.last n) ≠ flipL x } := by
      rw [Fintype.card_congr (cycRedWordSuccEquivWalk n), Fintype.card_sigma]
    have hterm : ∀ x : Fin d × Bool,
        2 * (d : ℤ) * (Fintype.card { w : Walk d x n // w.1 (Fin.last n) ≠ flipL x } : ℤ) =
        (2 * (d : ℤ) - 1) ^ (n + 1) + (d : ℤ) + ((d : ℤ) - 1) * (-1 : ℤ) ^ (n + 1) := by
      intro x
      have hgood : Fintype.card { w : Walk d x n // w.1 (Fin.last n) ≠ flipL x } =
          (walkCounts x n).1 + (walkCounts x n).2.2 := by
        rw [Fintype.card_subtype]
        have hsum := sum_walk_partition x n
          (fun y ↦ if y ≠ flipL x then 1 else 0) 1 0 1
          (by simp [(flipL_ne_self x).symm]) (by simp) (fun y _ hy2 ↦ by simp [hy2])
        simp only [Finset.sum_boole, Nat.cast_id] at hsum
        simpa using hsum
      obtain ⟨_, h2, h3⟩ := walkCounts_closed_form x n
      have hSO : ((walkCounts x n).1 : ℤ) + ((walkCounts x n).2.2 : ℤ) =
          (2 * (d : ℤ) - 1) ^ n - ((walkCounts x n).2.1 : ℤ) := by linarith
      rw [hgood]
      push_cast
      calc
        2 * (d : ℤ) * (((walkCounts x n).1 : ℤ) + ((walkCounts x n).2.2 : ℤ))
          = 2 * (d : ℤ) * (2 * (d : ℤ) - 1) ^ n - 2 * (d : ℤ) * ((walkCounts x n).2.1 : ℤ) := by
              rw [hSO]; ring
        _ = (2 * (d : ℤ) - 1) ^ (n + 1) + (d : ℤ) + ((d : ℤ) - 1) * (-1 : ℤ) ^ (n + 1) := by
              rw [h3]; ring
    have hsum : 2 * (d : ℤ) * (Fintype.card (CycRedWord (Fin d) (n + 1)) : ℤ) =
        2 * (d : ℤ) *
          ((2 * (d : ℤ) - 1) ^ (n + 1) + (d : ℤ) + ((d : ℤ) - 1) * (-1 : ℤ) ^ (n + 1)) := by
      have hcard_z : (Fintype.card (CycRedWord (Fin d) (n + 1)) : ℤ) =
          ∑ x : Fin d × Bool,
            (Fintype.card { w : Walk d x n // w.1 (Fin.last n) ≠ flipL x } : ℤ) := by
        exact_mod_cast hcard
      rw [hcard_z, Finset.mul_sum, Finset.sum_congr rfl fun x _ ↦ hterm x]
      have hcard_prod : (Finset.univ : Finset (Fin d × Bool)).card = 2 * d := by
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
      rw [Finset.sum_const, hcard_prod, nsmul_eq_mul]
      push_cast
      ring
    exact mul_left_cancel₀ (by omega : (2 * (d : ℤ)) ≠ 0) hsum

/-- Specialization of `FreeGroup.card_cycRedWord_fin` to 2 generators:
`(Fintype.card (CycRedWord (Fin 2) m) : ℤ) = 3 ^ m + 2 + (-1) ^ m`. -/
theorem card_cycRedWord_fin_two {m : ℕ} (hm : 0 < m) :
    (Fintype.card (CycRedWord (Fin 2) m) : ℤ) = 3 ^ m + 2 + (-1 : ℤ) ^ m := by
  have h := card_cycRedWord_fin 2 hm
  norm_num at h ⊢
  exact h

end WordCount

/-! ### Burnside Orbit Counting and Möbius Inversion -/

section BurnsideMoebius

private lemma rotate_gcd_of_rotate_eq {α : Type*} {L : List α} :
    ∀ a b : ℕ, L.rotate a = L → L.rotate b = L → L.rotate (Nat.gcd a b) = L := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 b =>
    intro _ hb
    simpa using hb
  | H1 a b ha ih =>
    intro ha_eq hb_eq
    rw [Nat.gcd_rec]
    apply ih _ ha_eq
    have hmul : ∀ q : ℕ, (L.rotate (b % a)).rotate (a * q) = L.rotate (b % a) := by
      intro q
      induction q with
      | zero => simp
      | succ q ihq =>
        calc
          (L.rotate (b % a)).rotate (a * (q + 1))
            = ((L.rotate (b % a)).rotate (a * q)).rotate a := by
                rw [Nat.mul_succ, ← List.rotate_rotate]
          _ = (L.rotate (b % a)).rotate a := by rw [ihq]
          _ = (L.rotate a).rotate (b % a) := by
                rw [List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
          _ = L.rotate (b % a) := by rw [ha_eq]
    have hrem : (L.rotate (b % a)).rotate (a * (b / a)) = L := by
      rw [List.rotate_rotate, Nat.mod_add_div, hb_eq]
    exact (hmul (b / a)).symm.trans hrem

private lemma rotate_mul_of_rotate_eq {α : Type*} {L : List α} {g : ℕ}
    (h : L.rotate g = L) : ∀ q : ℕ, L.rotate (g * q) = L
  | 0 => by simp
  | q + 1 => by
    rw [Nat.mul_succ, ← List.rotate_rotate, rotate_mul_of_rotate_eq h q, h]

private lemma rotate_eq_gcd_iff {α : Type*} {m : ℕ} (w : CycRedWord α m) (k : ℕ) :
    w.val.rotate k = w.val ↔ w.val.rotate (Nat.gcd k m) = w.val := by
  constructor
  · intro hk
    exact rotate_gcd_of_rotate_eq k m hk (by simpa [w.length_eq] using List.rotate_length w.val)
  · intro hg
    obtain ⟨q, hq⟩ := Nat.gcd_dvd_left k m
    rw [hq]
    exact rotate_mul_of_rotate_eq hg q

/-- Fixed points of cyclic rotation by `k` on `CycRedWord α m` biject with
`CycRedWord α (Nat.gcd k m)`. -/
def fixedRotateEquivCycRedWord (α : Type*) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    { w : CycRedWord α m // w.val.rotate k = w.val } ≃ CycRedWord α (Nat.gcd k m) :=
  let g := Nat.gcd k m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hm
  have hg_dvd : g ∣ m := Nat.gcd_dvd_right k m
  have hg_le : g ≤ m := Nat.le_of_dvd hm hg_dvd
  have hdiv_pos : 0 < m / g := Nat.div_pos hg_le hg_pos
  { toFun := fun ⟨w, hw⟩ ↦
      let q := m / g - 1
      have hq : m / g = q + 1 := (Nat.sub_add_cancel hdiv_pos).symm
      have hlen : w.val.length = (q + 1) * g := by
        rw [w.length_eq, ← hq, Nat.div_mul_cancel hg_dvd]
      have hrot_g : w.val.rotate g = w.val := (rotate_eq_gcd_iff w k).mp hw
      have hrep := flatten_replicate_take_eq_of_rotate_eq q g w.val hg_pos hlen hrot_g
      ⟨w.val.take g, show (w.val.take g).length = Nat.gcd k m by
          simp [List.length_take, w.length_eq, hg_le]; rfl,
        isCyclicallyReduced_take_of_flatten_replicate hdiv_pos
          (by rw [hq]; exact hrep.symm) w.isCyclicallyReduced⟩
    invFun := fun u ↦
      let val := (List.replicate (m / g) u.val).flatten
      have hlen : val.length = m := by
        rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, u.length_eq,
          Nat.div_mul_cancel hg_dvd]
      have hcr : IsCyclicallyReduced val := u.isCyclicallyReduced.flatten_replicate (m / g)
      have hrot_g : val.rotate g = val := by
        simpa [val, u.length_eq] using rotate_flatten_replicate_eq hdiv_pos u.val
      ⟨⟨val, hlen, hcr⟩, (rotate_eq_gcd_iff ⟨val, hlen, hcr⟩ k).mpr hrot_g⟩
    left_inv := fun ⟨w, hw⟩ ↦ by
      ext1; ext1
      let q := m / g - 1
      have hq : m / g = q + 1 := (Nat.sub_add_cancel hdiv_pos).symm
      have hlen : w.val.length = (q + 1) * g := by
        rw [w.length_eq, ← hq, Nat.div_mul_cancel hg_dvd]
      have hrot_g : w.val.rotate g = w.val := (rotate_eq_gcd_iff w k).mp hw
      have hrep := flatten_replicate_take_eq_of_rotate_eq q g w.val hg_pos hlen hrot_g
      simpa [hq] using hrep
    right_inv := fun u ↦ by
      ext1
      simpa [u.length_eq] using take_flatten_replicate_eq hdiv_pos u.val }

@[simp, grind =]
theorem fixedRotateEquivCycRedWord_apply (α : Type*) {m : ℕ} (hm : 0 < m) (k : ℕ)
    (w : { w : CycRedWord α m // w.val.rotate k = w.val }) :
    (fixedRotateEquivCycRedWord α hm k w).val = w.1.val.take (Nat.gcd k m) := by
  rfl

@[simp, grind =]
theorem fixedRotateEquivCycRedWord_symm_apply (α : Type*) {m : ℕ} (hm : 0 < m) (k : ℕ)
    (u : CycRedWord α (Nat.gcd k m)) :
    ((fixedRotateEquivCycRedWord α hm k).symm u).1.val =
      (List.replicate (m / Nat.gcd k m) u.val).flatten := by
  rfl

private lemma burnside_zmod_helper {X : Type*} {m : ℕ} [NeZero m] [Fintype X]
    [AddAction (ZMod m) X] [DecidableRel (AddAction.orbitRel (ZMod m) X).r]
    [∀ k : ZMod m, Fintype (AddAction.fixedBy X k)] :
    (∑ k : ZMod m, Fintype.card (AddAction.fixedBy X k)) =
      m * Fintype.card (AddAction.orbitRel.Quotient (ZMod m) X) := by
  have hburn := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (G := ZMod m) (X := X)
  rw [ZMod.card, mul_comm] at hburn
  exact hburn

private instance zmodAddActionCycRed (α : Type*) {m : ℕ} [NeZero m] :
    AddAction (ZMod m) (CycRedWord α m) where
  vadd := fun k w ↦ w.rotate k.val
  zero_vadd := fun w ↦ by
    change w.rotate (0 : ZMod m).val = w
    simp
  add_vadd := fun k₁ k₂ w ↦ by
    change w.rotate (k₁ + k₂).val = (w.rotate k₂.val).rotate k₁.val
    ext1
    simp [ZMod.val_add, ← w.length_eq, List.rotate_mod, Nat.add_comm]

private lemma zmodAddActionCycRed_orbit_iff {α : Type*} {m : ℕ} [NeZero m]
    (u v : CycRedWord α m) :
    AddAction.orbitRel (ZMod m) (CycRedWord α m) u v ↔ NecklaceRel u v := by
  rw [AddAction.orbitRel_apply]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : v.rotate k.val = u := hk
    exact (necklaceRel_equivalence α m).symm ⟨k.val, (congrArg CycRedWord.val hk').symm⟩
  · intro huv
    obtain ⟨k, hk⟩ := (necklaceRel_equivalence α m).symm huv
    refine ⟨(k : ZMod m), ?_⟩
    ext1
    change (v.rotate ((k : ZMod m).val)).val = u.val
    have hm_len : k % m = k % v.val.length := by rw [v.length_eq]
    rw [CycRedWord.val_rotate, ZMod.val_natCast, hm_len, List.rotate_mod]
    exact hk.symm

/-- Burnside's orbit-counting formula for reduced necklaces of length `m > 0`. -/
theorem length_mul_card_reducedNecklace (α : Type*) [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 0 < m) :
    m * Fintype.card (ReducedNecklace α m) =
      ∑ g ∈ m.divisors, Nat.totient (m / g) * Fintype.card (CycRedWord α g) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have hburn := burnside_zmod_helper (X := CycRedWord α m) (m := m)
  have hquot : Fintype.card (AddAction.orbitRel.Quotient (ZMod m) (CycRedWord α m)) =
      Fintype.card (ReducedNecklace α m) :=
    Fintype.card_congr
      { toFun := Quotient.map' id fun u v h ↦ (zmodAddActionCycRed_orbit_iff u v).mp h
        invFun := Quotient.map' id fun u v h ↦ (zmodAddActionCycRed_orbit_iff u v).mpr h
        left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
        right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  rw [hquot] at hburn
  rw [← hburn]
  have hfixed : ∀ k : ZMod m,
      Fintype.card (AddAction.fixedBy (CycRedWord α m) k) =
        Fintype.card (CycRedWord α (Nat.gcd k.val m)) := by
    intro k
    refine Fintype.card_congr ((Equiv.subtypeEquivRight fun w ↦ by
      change w.rotate k.val = w ↔ w.val.rotate k.val = w.val
      exact CycRedWord.ext_iff).trans
      (fixedRotateEquivCycRedWord α hm k.val))
  rw [Finset.sum_congr rfl fun k _ ↦ hfixed k]
  have hzmod : ∑ k : ZMod m, Fintype.card (CycRedWord α (Nat.gcd k.val m)) =
      ∑ k ∈ Finset.range m, Fintype.card (CycRedWord α (Nat.gcd m k)) := by
    have hfin : ∑ k : ZMod m, Fintype.card (CycRedWord α (Nat.gcd k.val m)) =
        ∑ k : Fin m, Fintype.card (CycRedWord α (Nat.gcd m k.1)) :=
      (Fintype.sum_equiv (ZMod.finEquiv m).toEquiv _ _ fun k ↦ by
        have hv : ((ZMod.finEquiv m).toEquiv k).val = k.1 := by
          cases m with
          | zero => exact absurd rfl hm.ne'
          | succ n => rfl
        rw [hv, Nat.gcd_comm]).symm
    rw [hfin, Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card (CycRedWord α (Nat.gcd m k)))]
  rw [hzmod]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.range m) (t := m.divisors)
    (g := fun k ↦ Nat.gcd m k)
    (fun k _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m k, hm.ne'⟩)
    (fun k ↦ Fintype.card (CycRedWord α (Nat.gcd m k)))
  rw [← hfib]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hcongr : ∑ k ∈ Finset.range m with Nat.gcd m k = g,
      Fintype.card (CycRedWord α (Nat.gcd m k)) =
      ∑ k ∈ Finset.range m with Nat.gcd m k = g, Fintype.card (CycRedWord α g) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul,
    ← Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hg)]

/-- Burnside's orbit-counting formula for reduced bracelets of length `m > 0`. -/
theorem two_mul_length_mul_card_reducedBracelet (α : Type*) [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 0 < m) :
    2 * m * Fintype.card (ReducedBracelet α m) =
      ∑ g ∈ m.divisors, Nat.totient (m / g) * Fintype.card (CycRedWord α g) := by
  rw [mul_assoc, mul_comm m _, ← mul_assoc,
    two_mul_card_reducedBracelet_eq_card_reducedNecklace α hm, mul_comm _ m,
    length_mul_card_reducedNecklace α hm]

/-- Burnside's orbit-counting formula in `ℤ` for reduced bracelets over `Fin d`. -/
theorem two_mul_length_mul_card_reducedBracelet_fin (d : ℕ) {m : ℕ} (hm : 0 < m) :
    2 * (m : ℤ) * Fintype.card (ReducedBracelet (Fin d) m) =
      ∑ g ∈ m.divisors, (Nat.totient (m / g) : ℤ) * Fintype.card (CycRedWord (Fin d) g) := by
  exact_mod_cast two_mul_length_mul_card_reducedBracelet (Fin d) hm

private noncomputable def minPeriodCycRed {α : Type*} {m : ℕ} (hm : 0 < m)
    (w : CycRedWord α m) : ℕ := by
  classical
  exact Nat.find (⟨m, hm, by simpa [w.length_eq] using List.rotate_length w.val⟩ :
    ∃ p, 0 < p ∧ w.val.rotate p = w.val)

private lemma minPeriodCycRed_spec {α : Type*} {m : ℕ} (hm : 0 < m) (w : CycRedWord α m) :
    0 < minPeriodCycRed hm w ∧ w.val.rotate (minPeriodCycRed hm w) = w.val := by
  classical
  simpa only [minPeriodCycRed] using
    Nat.find_spec (⟨m, hm, by simpa [w.length_eq] using List.rotate_length w.val⟩ :
      ∃ p, 0 < p ∧ w.val.rotate p = w.val)

private lemma minPeriodCycRed_dvd_iff {α : Type*} {m : ℕ} (hm : 0 < m)
    (w : CycRedWord α m) (d : ℕ) :
    minPeriodCycRed hm w ∣ d ↔ w.val.rotate d = w.val := by
  obtain ⟨hp_pos, hp_eq⟩ := minPeriodCycRed_spec hm w
  constructor
  · rintro ⟨q, rfl⟩
    exact rotate_mul_of_rotate_eq hp_eq q
  · intro hd
    have hgcd := rotate_gcd_of_rotate_eq (minPeriodCycRed hm w) d hp_eq hd
    have hgcd_pos : 0 < Nat.gcd (minPeriodCycRed hm w) d := Nat.gcd_pos_of_pos_left d hp_pos
    have hle : minPeriodCycRed hm w ≤ Nat.gcd (minPeriodCycRed hm w) d := by
      classical
      simpa only [minPeriodCycRed] using Nat.find_min'
        (⟨m, hm, by simpa [w.length_eq] using List.rotate_length w.val⟩ :
          ∃ p, 0 < p ∧ w.val.rotate p = w.val) ⟨hgcd_pos, hgcd⟩
    have hdvd : Nat.gcd (minPeriodCycRed hm w) d ≤ minPeriodCycRed hm w :=
      Nat.le_of_dvd hp_pos (Nat.gcd_dvd_left _ _)
    have heq : Nat.gcd (minPeriodCycRed hm w) d = minPeriodCycRed hm w :=
      Nat.le_antisymm hdvd hle
    rw [← heq]
    exact Nat.gcd_dvd_right _ _

private lemma flatten_replicate_mul {β : Type*} (a b : ℕ) (l : List β) :
    (List.replicate a (List.replicate b l).flatten).flatten =
      (List.replicate (a * b) l).flatten := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm (a * b) b,
      List.replicate_add, List.flatten_append]

private def minPeriodFiberEquiv {α : Type*} {m g : ℕ} (hm : 0 < m) (hg : g ∣ m) :
    { w : CycRedWord α m // minPeriodCycRed hm w = g } ≃
      { u : CycRedWord α g // IsPrimitiveCycRed u } :=
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg hm
  have hg_le : g ≤ m := Nat.le_of_dvd hm hg
  have hdiv_pos : 0 < m / g := Nat.div_pos hg_le hg_pos
  { toFun := fun ⟨w, hw⟩ ↦
      let q := m / g - 1
      have hq : m / g = q + 1 := (Nat.sub_add_cancel hdiv_pos).symm
      have hlen : w.val.length = (q + 1) * g := by
        rw [w.length_eq, ← hq, Nat.div_mul_cancel hg]
      have hrot : w.val.rotate g = w.val := (minPeriodCycRed_dvd_iff hm w g).mp (hw ▸ dvd_rfl)
      have hrep := flatten_replicate_take_eq_of_rotate_eq q g w.val hg_pos hlen hrot
      let u : CycRedWord α g := ⟨w.val.take g, by simp [List.length_take, w.length_eq, hg_le],
        isCyclicallyReduced_take_of_flatten_replicate hdiv_pos
          (by rw [hq]; exact hrep.symm) w.isCyclicallyReduced⟩
      ⟨u, by
        refine ⟨hg_pos, fun d hd0 hdg hd_dvd hdu ↦ ?_⟩
        obtain ⟨r, hr⟩ := hd_dvd
        have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at hr; omega
        have hu_len : u.val.length = ((r - 1) + 1) * d := by
          rw [u.length_eq, hr, Nat.sub_add_cancel hr_pos, mul_comm]
        have hu_rep := flatten_replicate_take_eq_of_rotate_eq (r - 1) d u.val hd0 hu_len hdu
        have hw_rep : w.val = (List.replicate (m / d) (u.val.take d)).flatten := by
          have hm_div : m / d = (m / g) * r := by
            calc
              m / d = ((m / g) * g) / d := by rw [Nat.div_mul_cancel hg]
              _ = ((m / g) * (d * r)) / d := by rw [hr]
              _ = (d * ((m / g) * r)) / d := by congr 1; ring
              _ = (m / g) * r := Nat.mul_div_cancel_left _ hd0
          have hut_eq : w.val.take g = u.val := rfl
          have hrep' : w.val = (List.replicate (m / g) u.val).flatten := by
            rw [← hut_eq, hq]; exact hrep.symm
          have hu_rep' : u.val = (List.replicate r (u.val.take d)).flatten := by
            rw [← Nat.sub_add_cancel hr_pos]; exact hu_rep.symm
          rw [hm_div, ← flatten_replicate_mul, ← hu_rep', ← hrep']
        have hw_rot_d : w.val.rotate d = w.val := by
          have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_trans hdg.le hg_le) hd0
          have hut_len : (u.val.take d).length = d := by
            rw [List.length_take, u.length_eq]; exact min_eq_left hdg.le
          have hrot_rep := rotate_flatten_replicate_eq hmd_pos (u.val.take d)
          rwa [hut_len, ← hw_rep] at hrot_rep
        have hmin_dvd := (minPeriodCycRed_dvd_iff hm w d).mpr hw_rot_d
        rw [hw] at hmin_dvd
        exact absurd (Nat.le_of_dvd hd0 hmin_dvd) (not_le_of_gt hdg)⟩
    invFun := fun ⟨u, hu⟩ ↦
      let val := (List.replicate (m / g) u.val).flatten
      have hlen : val.length = m := by
        rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, u.length_eq,
          Nat.div_mul_cancel hg]
      have hcr : IsCyclicallyReduced val := u.isCyclicallyReduced.flatten_replicate (m / g)
      let w : CycRedWord α m := ⟨val, hlen, hcr⟩
      have hw_rot_g : w.val.rotate g = w.val := by
        simpa [w, val, u.length_eq] using rotate_flatten_replicate_eq hdiv_pos u.val
      ⟨w, by
        have hmin_dvd_g : minPeriodCycRed hm w ∣ g := (minPeriodCycRed_dvd_iff hm w g).mpr hw_rot_g
        obtain ⟨p_pos, hp_eq⟩ := minPeriodCycRed_spec hm w
        set p := minPeriodCycRed hm w
        have hp_le_g : p ≤ g := Nat.le_of_dvd hg_pos hmin_dvd_g
        by_contra hp_ne
        have hp_lt_g : p < g := lt_of_le_of_ne hp_le_g hp_ne
        obtain ⟨r, hr⟩ := hmin_dvd_g
        have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at hr; omega
        have hlen_p : w.val.length = (m / g * r - 1 + 1) * p := by
          have hm_p : m / g * r * p = m := by
            calc
              m / g * r * p = m / g * (p * r) := by ring
              _ = m / g * g := by rw [← hr]
              _ = m := Nat.div_mul_cancel hg
          rw [w.length_eq, Nat.sub_add_cancel (Nat.mul_pos hdiv_pos hr_pos), hm_p]
        have hrep_p := flatten_replicate_take_eq_of_rotate_eq (m / g * r - 1) p w.val p_pos
          hlen_p hp_eq
        have hu_eq : u.val = w.val.take g := by
          simpa [w, val, u.length_eq] using (take_flatten_replicate_eq hdiv_pos u.val).symm
        have hu_take : u.val = (List.replicate r (w.val.take p)).flatten := by
          have htake_len : (List.replicate r (w.val.take p)).flatten.length = g := by
            have hp_le_m : p ≤ m := Nat.le_trans hp_le_g hg_le
            simp [List.length_flatten, List.map_replicate, List.length_take, w.length_eq, hp_le_m,
              hr, mul_comm]
          have hrep_eq : w.val =
              (List.replicate (m / g) (List.replicate r (w.val.take p)).flatten).flatten := by
            rw [flatten_replicate_mul, ← Nat.sub_add_cancel (Nat.mul_pos hdiv_pos hr_pos)]
            exact hrep_p.symm
          have htk := take_flatten_replicate_eq hdiv_pos (List.replicate r (w.val.take p)).flatten
          rw [htake_len, ← hrep_eq, ← hu_eq] at htk
          exact htk
        have hu_rot_p : u.val.rotate p = u.val := by
          have hp_le_m : p ≤ m := Nat.le_trans hp_le_g hg_le
          have htp_len : (w.val.take p).length = p := by
            rw [List.length_take, w.length_eq]; exact min_eq_left hp_le_m
          have hrot_rep := rotate_flatten_replicate_eq hr_pos (w.val.take p)
          rwa [htp_len, ← hu_take] at hrot_rep
        exact hu.2 p p_pos hp_lt_g ⟨r, hr⟩ hu_rot_p⟩
    left_inv := fun ⟨w, hw⟩ ↦ by
      ext1; ext1
      let q := m / g - 1
      have hq : m / g = q + 1 := (Nat.sub_add_cancel hdiv_pos).symm
      have hlen : w.val.length = (q + 1) * g := by
        rw [w.length_eq, ← hq, Nat.div_mul_cancel hg]
      have hrot : w.val.rotate g = w.val := (minPeriodCycRed_dvd_iff hm w g).mp (hw ▸ dvd_rfl)
      have hrep := flatten_replicate_take_eq_of_rotate_eq q g w.val hg_pos hlen hrot
      simpa [hq] using hrep
    right_inv := fun ⟨u, _⟩ ↦ by
      ext1; ext1
      simpa [u.length_eq] using take_flatten_replicate_eq hdiv_pos u.val }

private lemma sum_card_primitiveCycRed_eq (α : Type*) [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 0 < m) :
    ∑ g ∈ m.divisors, Fintype.card { u : CycRedWord α g // IsPrimitiveCycRed u } =
      Fintype.card (CycRedWord α m) := by
  classical
  have hpart : Fintype.card (CycRedWord α m) =
      ∑ g ∈ m.divisors, Fintype.card { w : CycRedWord α m // minPeriodCycRed hm w = g } := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := minPeriodCycRed hm)
      (s := (Finset.univ : Finset (CycRedWord α m))) (t := m.divisors) fun w _ ↦
        Nat.mem_divisors.mpr ⟨(minPeriodCycRed_dvd_iff hm w m).mpr
          (by simpa [w.length_eq] using List.rotate_length w.val), hm.ne'⟩
    rw [Finset.card_univ] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Fintype.card_subtype]
  rw [hpart]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  exact Fintype.card_congr (minPeriodFiberEquiv hm (Nat.dvd_of_mem_divisors hg)).symm

private instance zmodAddActionPrim (α : Type*) {m : ℕ} [NeZero m] :
    AddAction (ZMod m) { u : CycRedWord α m // IsPrimitiveCycRed u } where
  vadd := fun k u ↦ ⟨k +ᵥ u.1,
    (isPrimitiveCycRed_iff_of_necklaceRel
      ((zmodAddActionCycRed_orbit_iff (k +ᵥ u.1) u.1).mp ⟨k, rfl⟩)).mpr u.2⟩
  zero_vadd := fun u ↦ Subtype.ext (zero_vadd _ u.1)
  add_vadd := fun k₁ k₂ u ↦ Subtype.ext (add_vadd k₁ k₂ u.1)

private lemma length_mul_card_primitiveNecklace (α : Type*) [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 0 < m) :
    m * Fintype.card (PrimitiveNecklace α m) =
      Fintype.card { u : CycRedWord α m // IsPrimitiveCycRed u } := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have hburn := burnside_zmod_helper (X := { u : CycRedWord α m // IsPrimitiveCycRed u }) (m := m)
  have horbit_iff : ∀ u v : { u : CycRedWord α m // IsPrimitiveCycRed u },
      AddAction.orbitRel (ZMod m) { u : CycRedWord α m // IsPrimitiveCycRed u } u v ↔
        NecklaceRel u.1 v.1 := by
    intro u v
    rw [AddAction.orbitRel_apply]
    constructor
    · rintro ⟨k, hk⟩
      have hk' : k +ᵥ v.1 = u.1 := congrArg Subtype.val hk
      exact (zmodAddActionCycRed_orbit_iff u.1 v.1).mp ⟨k, hk'⟩
    · intro huv
      obtain ⟨k, hk⟩ := (zmodAddActionCycRed_orbit_iff u.1 v.1).mpr huv
      refine ⟨k, Subtype.ext ?_⟩
      change k +ᵥ v.1 = u.1
      exact hk
  have hquot : Fintype.card
      (AddAction.orbitRel.Quotient (ZMod m) { u : CycRedWord α m // IsPrimitiveCycRed u }) =
      Fintype.card (PrimitiveNecklace α m) := by
    let toPrim : AddAction.orbitRel.Quotient (ZMod m)
        { u : CycRedWord α m // IsPrimitiveCycRed u } → PrimitiveNecklace α m :=
      Quotient.lift (fun u ↦ ⟨Quotient.mk (necklaceSetoid α m) u.1, by simp [u.2]⟩)
        fun u v h ↦ Subtype.ext (Quotient.sound ((horbit_iff u v).mp h))
    refine Fintype.card_congr (Equiv.ofBijective toPrim ⟨?_, ?_⟩)
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂' q₁ q₂ (fun u v huv ↦ ?_) hq
      have heq : Quotient.mk (necklaceSetoid α m) u.1 = Quotient.mk (necklaceSetoid α m) v.1 :=
        congrArg Subtype.val huv
      exact Quotient.sound' ((horbit_iff u v).mpr (Quotient.exact heq))
    · rintro ⟨n, hn⟩
      obtain ⟨w, rfl⟩ := Quotient.exists_rep n
      have hw : IsPrimitiveCycRed w := by simpa [isPrimitiveNecklace_mk] using hn
      exact ⟨Quotient.mk'' ⟨w, hw⟩, rfl⟩
  rw [hquot] at hburn
  rw [← hburn]
  have hzero : Fintype.card
      (AddAction.fixedBy { u : CycRedWord α m // IsPrimitiveCycRed u } (0 : ZMod m)) =
      Fintype.card { u : CycRedWord α m // IsPrimitiveCycRed u } :=
    Fintype.card_congr ⟨fun x ↦ x.1, fun u ↦ ⟨u, zero_vadd _ u⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hnonzero : ∀ k : ZMod m, k ≠ 0 →
      Fintype.card (AddAction.fixedBy { u : CycRedWord α m // IsPrimitiveCycRed u } k) = 0 := by
    intro k hk
    refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨⟨u, hu⟩, hfix⟩ ↦ ?_⟩
    have hrot : u.val.rotate k.val = u.val := by
      have h1 : (k +ᵥ (⟨u, hu⟩ : { w : CycRedWord α m // IsPrimitiveCycRed w })).1.val = u.val :=
        congrArg (fun x : { u : CycRedWord α m // IsPrimitiveCycRed u } ↦ x.1.val) hfix
      change u.val.rotate k.val = u.val at h1
      exact h1
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hk ((ZMod.val_eq_zero k).mp h0)
    have hgcd := (rotate_eq_gcd_iff u k.val).mp hrot
    have hg_pos : 0 < Nat.gcd k.val m := Nat.gcd_pos_of_pos_left m hk_pos
    have hg_lt : Nat.gcd k.val m < m := lt_of_le_of_lt (Nat.gcd_le_left m hk_pos) k.val_lt
    exact hu.2 (Nat.gcd k.val m) hg_pos hg_lt (Nat.gcd_dvd_right k.val m) hgcd
  rw [Finset.sum_eq_single 0 (fun k _ hk ↦ hnonzero k hk) (fun h0 ↦ absurd (Finset.mem_univ 0) h0),
    hzero]

/-- Möbius-inversion formula in `ℤ` for Lyndon bracelets of length `m > 0`. -/
theorem two_mul_length_mul_card_lyndonBracelet (α : Type*) [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 0 < m) :
    2 * (m : ℤ) * Fintype.card (LyndonBracelet α m) =
      ∑ g ∈ m.divisors, μ (m / g) * Fintype.card (CycRedWord α g) := by
  let f : ℕ → ℤ := fun k ↦ if hk : 0 < k then
    (Fintype.card { u : CycRedWord α k // IsPrimitiveCycRed u } : ℤ) else 0
  let g : ℕ → ℤ := fun k ↦ (Fintype.card (CycRedWord α k) : ℤ)
  have hsum : ∀ k > 0, ∑ i ∈ k.divisors, f i = g k := by
    intro k hk
    have hcongr : ∑ i ∈ k.divisors, f i =
        ∑ i ∈ k.divisors, (Fintype.card { u : CycRedWord α i // IsPrimitiveCycRed u } : ℤ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [f, Nat.pos_of_mem_divisors hi]
    rw [hcongr]
    dsimp only [g]
    exact_mod_cast sum_card_primitiveCycRed_eq α hk
  have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)).mp hsum m hm
  simp only [Int.cast_id] at hmob
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ μ x * g y)] at hmob
  have hfm : f m = (Fintype.card { u : CycRedWord α m // IsPrimitiveCycRed u } : ℤ) := by
    simp [f, hm]
  rw [hfm] at hmob
  have h2m : 2 * (m : ℤ) * Fintype.card (LyndonBracelet α m) =
      (Fintype.card { u : CycRedWord α m // IsPrimitiveCycRed u } : ℤ) := by
    have hnat : 2 * m * Fintype.card (LyndonBracelet α m) =
        Fintype.card { u : CycRedWord α m // IsPrimitiveCycRed u } := by
      rw [mul_assoc, mul_comm m _, ← mul_assoc,
        two_mul_card_lyndonBracelet_eq_card_primitiveNecklace α hm, mul_comm _ m,
        length_mul_card_primitiveNecklace α hm]
    exact_mod_cast hnat
  rw [h2m, ← hmob]

/-- Möbius-inversion formula in `ℤ` for Lyndon bracelets over `Fin d`. -/
theorem two_mul_length_mul_card_lyndonBracelet_fin (d : ℕ) {m : ℕ} (hm : 0 < m) :
    2 * (m : ℤ) * Fintype.card (LyndonBracelet (Fin d) m) =
      ∑ g ∈ m.divisors, μ (m / g) * Fintype.card (CycRedWord (Fin d) g) :=
  two_mul_length_mul_card_lyndonBracelet (Fin d) hm

end BurnsideMoebius

/-! ### Exact Table 1 (`\label{tab2}`) Base Word Counts for 2 Generators -/

section Table1

private lemma two_mul_length_mul_card_reducedBracelet_fin_two {m : ℕ} (hm : 0 < m) :
    2 * (m : ℤ) * Fintype.card (ReducedBracelet (Fin 2) m) =
      ∑ g ∈ m.divisors, (Nat.totient (m / g) : ℤ) * (3 ^ g + 2 + (-1 : ℤ) ^ g) := by
  rw [two_mul_length_mul_card_reducedBracelet_fin 2 hm]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  rw [card_cycRedWord_fin_two (Nat.pos_of_mem_divisors hg)]

private lemma two_mul_length_mul_card_lyndonBracelet_fin_two {m : ℕ} (hm : 0 < m) :
    2 * (m : ℤ) * Fintype.card (LyndonBracelet (Fin 2) m) =
      ∑ g ∈ m.divisors, μ (m / g) * (3 ^ g + 2 + (-1 : ℤ) ^ g) := by
  rw [two_mul_length_mul_card_lyndonBracelet_fin 2 hm]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  rw [card_cycRedWord_fin_two (Nat.pos_of_mem_divisors hg)]

private lemma two_mul_prime_mul_card_reducedBracelet_fin_two {p : ℕ} (hp : p.Prime) :
    2 * (p : ℤ) * Fintype.card (ReducedBracelet (Fin 2) p) =
      ((p : ℤ) - 1) * 4 + (3 ^ p + 2 + (-1 : ℤ) ^ p) := by
  rw [two_mul_length_mul_card_reducedBracelet_fin_two hp.pos, hp.divisors,
    Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos, Nat.totient_one,
    Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]
  norm_num

private lemma two_mul_prime_mul_card_lyndonBracelet_fin_two {p : ℕ} (hp : p.Prime) :
    2 * (p : ℤ) * Fintype.card (LyndonBracelet (Fin 2) p) =
      -4 + (3 ^ p + 2 + (-1 : ℤ) ^ p) := by
  rw [two_mul_length_mul_card_lyndonBracelet_fin_two hp.pos, hp.divisors,
    Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos,
    ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp]
  norm_num

private lemma moebius_six : μ 6 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  norm_num

private lemma moebius_ten : μ 10 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 from rfl,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)]
  norm_num

private lemma moebius_four : μ 4 = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun h ↦ by
    have := h 2 (by decide); norm_num at this

private lemma moebius_eight : μ 8 = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun h ↦ by
    have := h 2 (by decide); norm_num at this

private lemma moebius_nine : μ 9 = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun h ↦ by
    have := h 3 (by decide); norm_num at this

private lemma eq_of_two_mul_mul_eq {N m : ℕ} {rhs : ℤ} (hm : 0 < m) (ans : ℕ)
    (h : 2 * (m : ℤ) * (N : ℤ) = rhs) (hrhs : rhs = 2 * (m : ℤ) * (ans : ℤ)) :
    N = ans := by
  have hz : (N : ℤ) = (ans : ℤ) :=
    mul_left_cancel₀ (by omega : 2 * (m : ℤ) ≠ 0) (h.trans hrhs)
  exact_mod_cast hz

/-- Reduced bracelets of length `1` on 2 generators: count is `2`. -/
theorem card_reducedBracelet_fin_two_one :
    Fintype.card (ReducedBracelet (Fin 2) 1) = 2 := by
  have h := two_mul_length_mul_card_reducedBracelet_fin_two Nat.one_pos
  exact eq_of_two_mul_mul_eq Nat.one_pos 2 h (by norm_num)

/-- Reduced bracelets of length `2` on 2 generators: count is `4`. -/
theorem card_reducedBracelet_fin_two_two :
    Fintype.card (ReducedBracelet (Fin 2) 2) = 4 := by
  have h := two_mul_prime_mul_card_reducedBracelet_fin_two Nat.prime_two
  exact eq_of_two_mul_mul_eq Nat.prime_two.pos 4 h (by norm_num)

/-- Reduced bracelets of length `3` on 2 generators: count is `6`. -/
theorem card_reducedBracelet_fin_two_three :
    Fintype.card (ReducedBracelet (Fin 2) 3) = 6 := by
  have h := two_mul_prime_mul_card_reducedBracelet_fin_two Nat.prime_three
  exact eq_of_two_mul_mul_eq Nat.prime_three.pos 6 h (by norm_num)

/-- Reduced bracelets of length `4` on 2 generators: count is `13`. -/
theorem card_reducedBracelet_fin_two_four :
    Fintype.card (ReducedBracelet (Fin 2) 4) = 13 := by
  have h := two_mul_length_mul_card_reducedBracelet_fin_two (by decide : 0 < 4)
  rw [show Nat.divisors 4 = {1, 2, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h
  have ht4 : Nat.totient 4 = 2 := by decide
  have ht2 : Nat.totient 2 = 1 := by decide
  exact eq_of_two_mul_mul_eq (by decide : 0 < 4) 13 h (by norm_num [ht4, ht2])

/-- Reduced bracelets of length `5` on 2 generators: count is `26`. -/
theorem card_reducedBracelet_fin_two_five :
    Fintype.card (ReducedBracelet (Fin 2) 5) = 26 := by
  have h := two_mul_prime_mul_card_reducedBracelet_fin_two (by decide : Nat.Prime 5)
  exact eq_of_two_mul_mul_eq (by decide : 0 < 5) 26 h (by norm_num)

/-- Reduced bracelets of length `6` on 2 generators: count is `66`. -/
theorem card_reducedBracelet_fin_two_six :
    Fintype.card (ReducedBracelet (Fin 2) 6) = 66 := by
  have h := two_mul_length_mul_card_reducedBracelet_fin_two (by decide : 0 < 6)
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  have ht6 : Nat.totient 6 = 2 := by decide
  have ht3 : Nat.totient 3 = 2 := by decide
  have ht2 : Nat.totient 2 = 1 := by decide
  exact eq_of_two_mul_mul_eq (by decide : 0 < 6) 66 h (by norm_num [ht6, ht3, ht2])

/-- Reduced bracelets of length `7` on 2 generators: count is `158`. -/
theorem card_reducedBracelet_fin_two_seven :
    Fintype.card (ReducedBracelet (Fin 2) 7) = 158 := by
  have h := two_mul_prime_mul_card_reducedBracelet_fin_two (by decide : Nat.Prime 7)
  exact eq_of_two_mul_mul_eq (by decide : 0 < 7) 158 h (by norm_num)

/-- Reduced bracelets of length `8` on 2 generators: count is `418`. -/
theorem card_reducedBracelet_fin_two_eight :
    Fintype.card (ReducedBracelet (Fin 2) 8) = 418 := by
  have h := two_mul_length_mul_card_reducedBracelet_fin_two (by decide : 0 < 8)
  rw [show Nat.divisors 8 = {1, 2, 4, 8} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  have ht8 : Nat.totient 8 = 4 := by decide
  have ht4 : Nat.totient 4 = 2 := by decide
  have ht2 : Nat.totient 2 = 1 := by decide
  exact eq_of_two_mul_mul_eq (by decide : 0 < 8) 418 h (by norm_num [ht8, ht4, ht2])

/-- Reduced bracelets of length `9` on 2 generators: count is `1098`. -/
theorem card_reducedBracelet_fin_two_nine :
    Fintype.card (ReducedBracelet (Fin 2) 9) = 1098 := by
  have h := two_mul_length_mul_card_reducedBracelet_fin_two (by decide : 0 < 9)
  rw [show Nat.divisors 9 = {1, 3, 9} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h
  have ht9 : Nat.totient 9 = 6 := by decide
  have ht3 : Nat.totient 3 = 2 := by decide
  exact eq_of_two_mul_mul_eq (by decide : 0 < 9) 1098 h (by norm_num [ht9, ht3])

/-- Reduced bracelets of length `10` on 2 generators: count is `2968`. -/
theorem card_reducedBracelet_fin_two_ten :
    Fintype.card (ReducedBracelet (Fin 2) 10) = 2968 := by
  have h := two_mul_length_mul_card_reducedBracelet_fin_two (by decide : 0 < 10)
  rw [show Nat.divisors 10 = {1, 2, 5, 10} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  have ht10 : Nat.totient 10 = 4 := by decide
  have ht5 : Nat.totient 5 = 4 := by decide
  have ht2 : Nat.totient 2 = 1 := by decide
  exact eq_of_two_mul_mul_eq (by decide : 0 < 10) 2968 h (by norm_num [ht10, ht5, ht2])

/-- Lyndon words (primitive reduced bracelets) of length `1` on 2 generators: count is `2`. -/
theorem card_lyndonBracelet_fin_two_one :
    Fintype.card (LyndonBracelet (Fin 2) 1) = 2 := by
  have h := two_mul_length_mul_card_lyndonBracelet_fin_two Nat.one_pos
  exact eq_of_two_mul_mul_eq Nat.one_pos 2 h
    (by norm_num [ArithmeticFunction.moebius_apply_one])

/-- Lyndon words (primitive reduced bracelets) of length `2` on 2 generators: count is `2`. -/
theorem card_lyndonBracelet_fin_two_two :
    Fintype.card (LyndonBracelet (Fin 2) 2) = 2 := by
  have h := two_mul_prime_mul_card_lyndonBracelet_fin_two Nat.prime_two
  exact eq_of_two_mul_mul_eq Nat.prime_two.pos 2 h (by norm_num)

/-- Lyndon words (primitive reduced bracelets) of length `3` on 2 generators: count is `4`. -/
theorem card_lyndonBracelet_fin_two_three :
    Fintype.card (LyndonBracelet (Fin 2) 3) = 4 := by
  have h := two_mul_prime_mul_card_lyndonBracelet_fin_two Nat.prime_three
  exact eq_of_two_mul_mul_eq Nat.prime_three.pos 4 h (by norm_num)

/-- Lyndon words (primitive reduced bracelets) of length `4` on 2 generators: count is `9`. -/
theorem card_lyndonBracelet_fin_two_four :
    Fintype.card (LyndonBracelet (Fin 2) 4) = 9 := by
  have h := two_mul_length_mul_card_lyndonBracelet_fin_two (by decide : 0 < 4)
  rw [show Nat.divisors 4 = {1, 2, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h
  have hm2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  exact eq_of_two_mul_mul_eq (by decide : 0 < 4) 9 h
    (by norm_num [moebius_four, hm2, ArithmeticFunction.moebius_apply_one])

/-- Lyndon words (primitive reduced bracelets) of length `5` on 2 generators: count is `24`. -/
theorem card_lyndonBracelet_fin_two_five :
    Fintype.card (LyndonBracelet (Fin 2) 5) = 24 := by
  have h := two_mul_prime_mul_card_lyndonBracelet_fin_two (by decide : Nat.Prime 5)
  exact eq_of_two_mul_mul_eq (by decide : 0 < 5) 24 h (by norm_num)

/-- Lyndon words (primitive reduced bracelets) of length `6` on 2 generators: count is `58`. -/
theorem card_lyndonBracelet_fin_two_six :
    Fintype.card (LyndonBracelet (Fin 2) 6) = 58 := by
  have h := two_mul_length_mul_card_lyndonBracelet_fin_two (by decide : 0 < 6)
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  have hm3 : μ 3 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have hm2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  exact eq_of_two_mul_mul_eq (by decide : 0 < 6) 58 h
    (by norm_num [moebius_six, hm3, hm2, ArithmeticFunction.moebius_apply_one])

/-- Lyndon words (primitive reduced bracelets) of length `7` on 2 generators: count is `156`. -/
theorem card_lyndonBracelet_fin_two_seven :
    Fintype.card (LyndonBracelet (Fin 2) 7) = 156 := by
  have h := two_mul_prime_mul_card_lyndonBracelet_fin_two (by decide : Nat.Prime 7)
  exact eq_of_two_mul_mul_eq (by decide : 0 < 7) 156 h (by norm_num)

/-- Lyndon words (primitive reduced bracelets) of length `8` on 2 generators: count is `405`. -/
theorem card_lyndonBracelet_fin_two_eight :
    Fintype.card (LyndonBracelet (Fin 2) 8) = 405 := by
  have h := two_mul_length_mul_card_lyndonBracelet_fin_two (by decide : 0 < 8)
  rw [show Nat.divisors 8 = {1, 2, 4, 8} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  have hm2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  exact eq_of_two_mul_mul_eq (by decide : 0 < 8) 405 h
    (by norm_num [moebius_eight, moebius_four, hm2, ArithmeticFunction.moebius_apply_one])

/-- Lyndon words (primitive reduced bracelets) of length `9` on 2 generators: count is `1092`. -/
theorem card_lyndonBracelet_fin_two_nine :
    Fintype.card (LyndonBracelet (Fin 2) 9) = 1092 := by
  have h := two_mul_length_mul_card_lyndonBracelet_fin_two (by decide : 0 < 9)
  rw [show Nat.divisors 9 = {1, 3, 9} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h
  have hm3 : μ 3 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
  exact eq_of_two_mul_mul_eq (by decide : 0 < 9) 1092 h
    (by norm_num [moebius_nine, hm3, ArithmeticFunction.moebius_apply_one])

/-- Lyndon words (primitive reduced bracelets) of length `10` on 2 generators: count is `2940`. -/
theorem card_lyndonBracelet_fin_two_ten :
    Fintype.card (LyndonBracelet (Fin 2) 10) = 2940 := by
  have h := two_mul_length_mul_card_lyndonBracelet_fin_two (by decide : 0 < 10)
  rw [show Nat.divisors 10 = {1, 2, 5, 10} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  have hm5 : μ 5 = -1 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)
  have hm2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  exact eq_of_two_mul_mul_eq (by decide : 0 < 10) 2940 h
    (by norm_num [moebius_ten, hm5, hm2, ArithmeticFunction.moebius_apply_one])

/-- Total number of Lyndon words of length `1 ≤ m ≤ 4` on 2 generators is `17`. -/
theorem sum_card_lyndonBracelet_fin_two_Icc_one_four :
    ∑ m ∈ Finset.Icc 1 4, Fintype.card (LyndonBracelet (Fin 2) m) = 17 := by
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    card_lyndonBracelet_fin_two_one, card_lyndonBracelet_fin_two_two,
    card_lyndonBracelet_fin_two_three, card_lyndonBracelet_fin_two_four]
  norm_num

/-- Total number of Lyndon words of length `1 ≤ m ≤ 5` on 2 generators is `41`. -/
theorem sum_card_lyndonBracelet_fin_two_Icc_one_five :
    ∑ m ∈ Finset.Icc 1 5, Fintype.card (LyndonBracelet (Fin 2) m) = 41 := by
  rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    card_lyndonBracelet_fin_two_one, card_lyndonBracelet_fin_two_two,
    card_lyndonBracelet_fin_two_three, card_lyndonBracelet_fin_two_four,
    card_lyndonBracelet_fin_two_five]
  norm_num

end Table1

end FreeGroup

end Papers.arxiv_2401_13859
