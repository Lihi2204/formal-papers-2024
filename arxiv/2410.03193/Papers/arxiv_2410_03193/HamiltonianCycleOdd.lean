module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Podrug, "Horadam cubes",
   arXiv:2410.03193, https://arxiv.org/abs/2410.03193. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03193.HamiltonianPath
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic

/-!
# Hamiltonian Cycles in Horadam Cubes: Odd `a, b` and Count Parity (Theorem 15)

This module formalizes Theorem 15 and the Horadam-count parity characterization for Corollary 3
from Section 8 of Luka Podrug, *"Horadam cubes"* (`arXiv:2410.03193v1`), under standard Lean
axioms:

* **Theorem 15 (`isHamiltonian_horadamCube_odd_odd`)**: when `a` and `b` are odd (`1 ≤ a`,
  `1 ≤ b`) and `2 ≤ k`, $\Pi^{a,b}_{3k - 1}$ is Hamiltonian, proved by building a spine-and-snake
  cycle `boxProdEvenCycle` on $P_{a+1} \square \Pi^{a,b}_{3k-3}$, folding $00(a-1)\Pi_{3k-4}$
  across $b + 1$ copies via `boxProdPathFold`, and splicing optional even blocks
  $P_{a-1} \square \Pi^{a,b}_{3k-2}$ and $P_{b-1} \square \Pi^{a,b}_{3k-3}$;
* **Parity characterization (`horadamCount_odd_of_odd_even`, `horadamCount_even_iff`)**: exact
  classification of when $s^{a,b}_n$ is even across all four parity classes of `(a, b)` for
  all `a, b : ℕ` and `1 ≤ n`.

## Main declarations

* `Papers.arxiv_2410_03193.isHamiltonian_horadamCube_odd_odd`
* `Papers.arxiv_2410_03193.horadamCount_odd_of_odd_even`
* `Papers.arxiv_2410_03193.horadamCount_even_iff`

## Source correspondence

Corresponds to Section 8, Theorem 15, Figures
`\label{fig: Hamil_cycle_in_Pi_5^{3,3}}` and `\label{fig: Hamil_cycle_in_Pi_6^{1,3}}`, and the
parity proof of Corollary 3
(`main.tex`, `arXiv:2410.03193v1`, lines 1211–1365).

## Formalization notes

Section 2 (`main.tex` line 112) introduces $a, b \ge 0$ without explicitly stating $a, b \ge 1$ in
Theorem 15 (`\label{tm: Hor_Ham_cycle_a_odd_b_odd}`, line 1212) or Corollary 3
(`cor: Hamiltonicity`, line 1357). Oddness in Theorem 15 already ensures `1 ≤ a` and `1 ≤ b`,
whereas Corollary 3 fails when $a = 0$ (for example, $s^{0,2}_3 = 0$ is even while $\Pi^{0,2}_3$ is
empty and non-Hamiltonian, and similarly $s^{0,1}_3 = 0$). Here `horadamCount_even_iff` holds for
all `a, b : ℕ` and `1 ≤ n`.
-/

public section

namespace Papers.arxiv_2410_03193

open SimpleGraph

/-! ### 1. Parity characterization of `horadamCount` -/

private lemma horadamCount_mod_two_even_even {a b : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0) :
    ∀ {n : ℕ}, 1 ≤ n → horadamCount a b n % 2 = 0
  | 0, hn => by omega
  | 1, _ => by rw [horadamCount_one]; exact ha
  | m + 2, _ => by
    rw [horadamCount_add_two, Nat.add_mod, Nat.mul_mod, Nat.mul_mod b, ha, hb]
    simp

private lemma horadamCount_mod_two_even_odd {a b : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 1) :
    ∀ n : ℕ, horadamCount a b n % 2 = (n + 1) % 2 := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [horadamCount_one, ha]
  | more m ih0 ih1 =>
    rw [horadamCount_add_two, Nat.add_mod, Nat.mul_mod, Nat.mul_mod b, ha, hb, ih0]
    omega

/-- When `a` is odd and `b` is even, every Horadam vertex count `horadamCount a b n` is odd. -/
theorem horadamCount_odd_of_odd_even {a b : ℕ} (ha : Odd a) (hb : Even b) (n : ℕ) :
    Odd (horadamCount a b n) := by
  rw [Nat.odd_iff]
  have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha
  have hb2 : b % 2 = 0 := Nat.even_iff.mp hb
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [horadamCount_one]; exact ha2
  | more m ih0 ih1 =>
    rw [horadamCount_add_two, Nat.add_mod, Nat.mul_mod, Nat.mul_mod b, ha2, hb2, ih1]
    simp

private lemma horadamCount_mod_two_odd_odd {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    ∀ n : ℕ, horadamCount a b n % 2 = if n % 3 = 2 then 0 else 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simpa [horadamCount_one] using ha
    | 2 => simpa using horadamCount_two_even ha hb
    | m + 3 =>
      have hrec :
          horadamCount a b (m + 3) =
            (a * a + b) * horadamCount a b (m + 1) + a * b * horadamCount a b m := by
        rw [horadamCount_add_two, horadamCount_add_two]
        ring
      have h1 : (a * a + b) % 2 = 0 := by rw [Nat.add_mod, Nat.mul_mod, ha, hb]
      have h2 : (a * b) % 2 = 1 := by rw [Nat.mul_mod, ha, hb]
      have ihm := ih m (by omega)
      rw [hrec, Nat.add_mod, Nat.mul_mod (a * a + b), Nat.mul_mod (a * b), h1, h2, ihm]
      split_ifs <;> omega

/-- Exact parity characterization of the Horadam vertex counts `horadamCount a b n` for all
`a, b : ℕ` and `1 ≤ n` (Corollary 3). -/
theorem horadamCount_even_iff {a b n : ℕ} (hn : 1 ≤ n) :
    Even (horadamCount a b n) ↔
      (Even a ∧ Even b) ∨ (Even a ∧ Odd b ∧ Odd n) ∨ (Odd a ∧ Odd b ∧ n % 3 = 2) := by
  rcases Nat.even_or_odd a with haE | haO <;> rcases Nat.even_or_odd b with hbE | hbO
  · have hev : Even (horadamCount a b n) :=
      Nat.even_iff.mpr
        (horadamCount_mod_two_even_even (Nat.even_iff.mp haE) (Nat.even_iff.mp hbE) hn)
    simp [hev, haE, hbE]
  · have hm := horadamCount_mod_two_even_odd (Nat.even_iff.mp haE) (Nat.odd_iff.mp hbO) n
    rw [Nat.even_iff, hm]
    have haNotOdd : ¬Odd a := Nat.not_odd_iff_even.mpr haE
    have hbNotEven : ¬Even b := Nat.not_even_iff_odd.mpr hbO
    simp only [haE, hbO, haNotOdd, hbNotEven, true_and, and_false, false_and, false_or, or_false]
    rw [Nat.odd_iff]
    omega
  · have hnot : ¬Even (horadamCount a b n) :=
      Nat.not_even_iff_odd.mpr (horadamCount_odd_of_odd_even haO hbE n)
    have haNotEven : ¬Even a := Nat.not_even_iff_odd.mpr haO
    have hbNotOdd : ¬Odd b := Nat.not_odd_iff_even.mpr hbE
    simp [hnot, haNotEven, hbNotOdd]
  · have hm := horadamCount_mod_two_odd_odd (Nat.odd_iff.mp haO) (Nat.odd_iff.mp hbO) n
    rw [Nat.even_iff, hm]
    have haNotEven : ¬Even a := Nat.not_even_iff_odd.mpr haO
    simp only [haO, hbO, haNotEven, false_and, false_or, true_and]
    split_ifs with h <;> simp [h]

/-! ### 2. Embeddings and walk helpers for Theorem 15 -/

private lemma headSingleProd_eq {a b n : ℕ} (x : Fin a) (w : HoradamVertex a b (n + 1)) :
    horadamHeadSingleProdEmb a b n (x, w) = horadamHeadSingleEmb x w := by
  rw [horadamHeadSingleProdEmb_apply, horadamHeadSingleEmb_apply]

private lemma headPairProd_eq {a b n : ℕ} (y : Fin b) (w : HoradamVertex a b n) :
    horadamHeadPairProdEmb a b n (y, w) = horadamHeadPairEmb y w := by
  rw [horadamHeadPairProdEmb_apply, horadamHeadPairEmb_apply]

private lemma horadamHeadSingleEmb_eq_iff {a b n : ℕ} {x₁ x₂ : Fin a}
    {w₁ w₂ : HoradamVertex a b (n + 1)} :
    horadamHeadSingleEmb x₁ w₁ = horadamHeadSingleEmb x₂ w₂ ↔ x₁ = x₂ ∧ w₁ = w₂ := by
  constructor
  · intro h
    have hde := congrArg (horadamVertexDecompEquiv a b n) h
    rw [horadamHeadSingleEmb_apply, horadamHeadSingleEmb_apply,
      horadamVertexDecompEquiv_apply_consSingle,
      horadamVertexDecompEquiv_apply_consSingle] at hde
    exact Prod.ext_iff.mp (Sum.inl.inj hde)
  · rintro ⟨rfl, rfl⟩; rfl

private lemma horadamHeadPairEmb_eq_iff {a b n : ℕ} {y₁ y₂ : Fin b}
    {w₁ w₂ : HoradamVertex a b n} :
    horadamHeadPairEmb y₁ w₁ = horadamHeadPairEmb y₂ w₂ ↔ y₁ = y₂ ∧ w₁ = w₂ := by
  constructor
  · intro h
    have hde := congrArg (horadamVertexDecompEquiv a b n) h
    rw [horadamHeadPairEmb_apply, horadamHeadPairEmb_apply,
      horadamVertexDecompEquiv_apply_consPair,
      horadamVertexDecompEquiv_apply_consPair] at hde
    have hpr := Prod.ext_iff.mp (Sum.inr.inj hde)
    have hfst := congrArg Fin.val hpr.1
    dsimp only at hfst
    exact ⟨Fin.ext (by omega), hpr.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma headSingle_ne_headPair {a b n : ℕ} (x : Fin a) (w₁ : HoradamVertex a b (n + 1))
    (y : Fin b) (w₂ : HoradamVertex a b n) :
    horadamHeadSingleEmb x w₁ ≠ horadamHeadPairEmb y w₂ := by
  intro h
  have hde := congrArg (horadamVertexDecompEquiv a b n) h
  rw [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply,
    horadamVertexDecompEquiv_apply_consSingle, horadamVertexDecompEquiv_apply_consPair] at hde
  exact Sum.inl_ne_inr hde

private def pathGraphShiftEmb (k m n : ℕ) (h : k + m ≤ n) : pathGraph m ↪g pathGraph n where
  toFun i := ⟨k + i.val, by omega⟩
  inj' _ _ hij := Fin.ext (by have := congrArg Fin.val hij; dsimp only at this; omega)
  map_rel_iff' {i j} := by
    simp only [pathGraph_adj]
    change (k + i.val) + 1 = k + j.val ∨ (k + j.val) + 1 = k + i.val ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
    omega

private def boxProdEmbLeft {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ↪g G₂) (H : SimpleGraph W) : (G₁ □ H) ↪g (G₂ □ H) where
  toFun p := (e p.1, p.2)
  inj' _ _ h := Prod.ext (e.injective (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  map_rel_iff' {p q} := by
    rcases p with ⟨x, y⟩
    rcases q with ⟨x', y'⟩
    change (G₂ □ H).Adj (e x, y) (e x', y') ↔ (G₁ □ H).Adj (x, y) (x', y')
    simp only [boxProd_adj, e.map_rel_iff, e.injective.eq_iff]

private def oddMidFun (a b m : ℕ) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (p : Fin (a + 1) × HoradamVertex a b (m + 1)) : HoradamVertex a b (m + 3) :=
  if h : p.1.val < a then
    horadamHeadSingleEmb (a := a) (b := b) (n := m + 1) ⟨0, ha1⟩
      (horadamHeadSingleEmb (a := a) (b := b) (n := m) ⟨p.1.val, h⟩ p.2)
  else
    horadamHeadPairEmb (a := a) (b := b) (n := m + 1) ⟨0, hb1⟩ p.2

private def oddMidEmb (a b m : ℕ) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) :
    (pathGraph (a + 1) □ horadamCube a b (m + 1)) ↪g horadamCube a b (m + 3) where
  toFun := oddMidFun a b m ha1 hb1
  inj' p₁ p₂ hp := by
    rcases p₁ with ⟨i₁, w₁⟩
    rcases p₂ with ⟨i₂, w₂⟩
    have hp' :
        (if h : i₁.val < a then
          horadamHeadSingleEmb (a := a) (b := b) (n := m + 1) ⟨0, ha1⟩
            (horadamHeadSingleEmb (a := a) (b := b) (n := m) ⟨i₁.val, h⟩ w₁)
        else horadamHeadPairEmb (a := a) (b := b) (n := m + 1) ⟨0, hb1⟩ w₁) =
        (if h : i₂.val < a then
          horadamHeadSingleEmb (a := a) (b := b) (n := m + 1) ⟨0, ha1⟩
            (horadamHeadSingleEmb (a := a) (b := b) (n := m) ⟨i₂.val, h⟩ w₂)
        else horadamHeadPairEmb (a := a) (b := b) (n := m + 1) ⟨0, hb1⟩ w₂) := hp
    have hi₁ := i₁.isLt
    have hi₂ := i₂.isLt
    by_cases h1 : i₁.val < a <;> by_cases h2 : i₂.val < a
    · rw [dite_eq_left h1, dite_eq_left h2, horadamHeadSingleEmb_eq_iff,
        horadamHeadSingleEmb_eq_iff] at hp'
      have hfst := congrArg Fin.val hp'.2.1
      dsimp only at hfst
      exact Prod.ext (Fin.ext hfst) hp'.2.2
    · rw [dite_eq_left h1, dite_eq_right h2] at hp'
      exact False.elim (headSingle_ne_headPair _ _ _ _ hp')
    · rw [dite_eq_right h1, dite_eq_left h2] at hp'
      exact False.elim (headSingle_ne_headPair _ _ _ _ hp'.symm)
    · rw [dite_eq_right h1, dite_eq_right h2, horadamHeadPairEmb_eq_iff] at hp'
      have hi12 : i₁ = i₂ := Fin.ext (by omega)
      exact Prod.ext hi12 hp'.2
  map_rel_iff' {p₁ p₂} := by
    rcases p₁ with ⟨i₁, w₁⟩
    rcases p₂ with ⟨i₂, w₂⟩
    change (horadamCube a b (m + 3)).Adj (oddMidFun a b m ha1 hb1 (i₁, w₁))
        (oddMidFun a b m ha1 hb1 (i₂, w₂)) ↔
      (pathGraph (a + 1) □ horadamCube a b (m + 1)).Adj (i₁, w₁) (i₂, w₂)
    dsimp only [oddMidFun]
    have hi₁ := i₁.isLt
    have hi₂ := i₂.isLt
    by_cases h1 : i₁.val < a <;> by_cases h2 : i₂.val < a
    · rw [dite_eq_left h1, dite_eq_left h2,
        (horadamHeadSingleEmb (a := a) (b := b) (n := m + 1) ⟨0, ha1⟩).map_rel_iff,
        ← headSingleProd_eq ⟨i₁.val, h1⟩ w₁, ← headSingleProd_eq ⟨i₂.val, h2⟩ w₂,
        (horadamHeadSingleProdEmb a b m).map_rel_iff]
      simp only [boxProd_adj, pathGraph_adj, Fin.ext_iff]
    · rw [dite_eq_left h1, dite_eq_right h2]
      have hne : i₁ ≠ i₂ := Fin.ne_of_val_ne (by omega)
      have hadj_iff : (pathGraph (a + 1)).Adj i₁ i₂ ↔ i₁.val + 1 = a := by
        simp only [pathGraph_adj]; omega
      simp only [boxProd_adj, hne, hadj_iff, and_false, or_false]
      rw [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply,
        horadamCube_consSingle_adj_consPair_iff ha1 hb1]
      simp only [true_and]
      constructor
      · intro heq
        rw [← horadamHeadSingleEmb_apply ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₂,
          horadamHeadSingleEmb_eq_iff] at heq
        have hfst := congrArg Fin.val heq.1
        dsimp only at hfst
        exact ⟨by omega, heq.2⟩
      · rintro ⟨hi, rfl⟩
        rw [← horadamHeadSingleEmb_apply ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₁]
        exact congrArg (fun j ↦ horadamHeadSingleEmb j w₁) (Fin.ext (by dsimp only; omega))
    · rw [dite_eq_right h1, dite_eq_left h2]
      have hne : i₁ ≠ i₂ := Fin.ne_of_val_ne (by omega)
      have hadj_iff : (pathGraph (a + 1)).Adj i₁ i₂ ↔ i₂.val + 1 = a := by
        simp only [pathGraph_adj]; omega
      simp only [boxProd_adj, hne, hadj_iff, and_false, or_false]
      rw [adj_comm, horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply,
        horadamCube_consSingle_adj_consPair_iff ha1 hb1]
      simp only [true_and]
      constructor
      · intro heq
        rw [← horadamHeadSingleEmb_apply ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₁,
          horadamHeadSingleEmb_eq_iff] at heq
        have hfst := congrArg Fin.val heq.1
        dsimp only at hfst
        exact ⟨by omega, heq.2.symm⟩
      · rintro ⟨hi, rfl⟩
        rw [← horadamHeadSingleEmb_apply ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₁]
        exact congrArg (fun j ↦ horadamHeadSingleEmb j w₁) (Fin.ext (by dsimp only; omega))
    · rw [dite_eq_right h1, dite_eq_right h2]
      have hi12 : i₁ = i₂ := Fin.ext (by omega)
      subst hi12
      have hnot : ¬(pathGraph (a + 1)).Adj i₁ i₁ := (pathGraph (a + 1)).loopless.irrefl i₁
      simp only [boxProd_adj, hnot, false_and, and_true, false_or]
      rw [(horadamHeadPairEmb (a := a) (b := b) (n := m + 1) ⟨0, hb1⟩).map_rel_iff]

private lemma oddMidEmb_lt {a b m : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) {i : Fin (a + 1)}
    (hi : i.val < a) (w : HoradamVertex a b (m + 1)) :
    oddMidEmb a b m ha1 hb1 (i, w) =
      horadamHeadSingleEmb ⟨0, ha1⟩ (horadamHeadSingleEmb ⟨i.val, hi⟩ w) := by
  change oddMidFun a b m ha1 hb1 (i, w) = _
  dsimp only [oddMidFun]
  exact dite_eq_left hi

private lemma oddMidEmb_last {a b m : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (w : HoradamVertex a b (m + 1)) :
    oddMidEmb a b m ha1 hb1 (⟨a, Nat.lt_succ_self a⟩, w) =
      horadamHeadPairEmb ⟨0, hb1⟩ w := by
  change oddMidFun a b m ha1 hb1 (⟨a, Nat.lt_succ_self a⟩, w) = _
  dsimp only [oddMidFun]
  exact dite_eq_right (Nat.lt_irrefl a)

private def oddFoldInnerFun (a b k : ℕ) (ha1 : 1 ≤ a)
    (p : Fin (b + 1) × HoradamVertex a b (k + 1)) : HoradamVertex a b (k + 3) :=
  if h : p.1.val = 0 then
    horadamHeadSingleEmb (a := a) (b := b) (n := k + 1) ⟨0, ha1⟩
      (horadamHeadSingleEmb (a := a) (b := b) (n := k)
        ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ p.2)
  else
    horadamHeadPairEmb (a := a) (b := b) (n := k + 1)
      ⟨p.1.val - 1, by have := p.1.isLt; omega⟩ p.2

private def oddFoldInnerEmb (a b k : ℕ) (ha1 : 1 ≤ a) :
    (pathGraph (b + 1) □ horadamCube a b (k + 1)) ↪g horadamCube a b (k + 3) where
  toFun := oddFoldInnerFun a b k ha1
  inj' p₁ p₂ hp := by
    rcases p₁ with ⟨j₁, w₁⟩
    rcases p₂ with ⟨j₂, w₂⟩
    have hp' :
        (if h : j₁.val = 0 then
          horadamHeadSingleEmb (a := a) (b := b) (n := k + 1) ⟨0, ha1⟩
            (horadamHeadSingleEmb (a := a) (b := b) (n := k)
              ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₁)
        else
          horadamHeadPairEmb (a := a) (b := b) (n := k + 1)
            ⟨j₁.val - 1, by have := j₁.isLt; omega⟩ w₁) =
        (if h : j₂.val = 0 then
          horadamHeadSingleEmb (a := a) (b := b) (n := k + 1) ⟨0, ha1⟩
            (horadamHeadSingleEmb (a := a) (b := b) (n := k)
              ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₂)
        else
          horadamHeadPairEmb (a := a) (b := b) (n := k + 1)
            ⟨j₂.val - 1, by have := j₂.isLt; omega⟩ w₂) := hp
    have hj₁ := j₁.isLt
    have hj₂ := j₂.isLt
    by_cases h1 : j₁.val = 0 <;> by_cases h2 : j₂.val = 0
    · rw [dite_eq_left h1, dite_eq_left h2, horadamHeadSingleEmb_eq_iff,
        horadamHeadSingleEmb_eq_iff] at hp'
      have hj12 : j₁ = j₂ := Fin.ext (by omega)
      exact Prod.ext hj12 hp'.2.2
    · rw [dite_eq_left h1, dite_eq_right h2] at hp'
      exact False.elim (headSingle_ne_headPair _ _ _ _ hp')
    · rw [dite_eq_right h1, dite_eq_left h2] at hp'
      exact False.elim (headSingle_ne_headPair _ _ _ _ hp'.symm)
    · rw [dite_eq_right h1, dite_eq_right h2, horadamHeadPairEmb_eq_iff] at hp'
      have hfst := congrArg Fin.val hp'.1
      dsimp only at hfst
      have hj12 : j₁ = j₂ := Fin.ext (by omega)
      exact Prod.ext hj12 hp'.2
  map_rel_iff' {p₁ p₂} := by
    rcases p₁ with ⟨j₁, w₁⟩
    rcases p₂ with ⟨j₂, w₂⟩
    change (horadamCube a b (k + 3)).Adj (oddFoldInnerFun a b k ha1 (j₁, w₁))
        (oddFoldInnerFun a b k ha1 (j₂, w₂)) ↔
      (pathGraph (b + 1) □ horadamCube a b (k + 1)).Adj (j₁, w₁) (j₂, w₂)
    dsimp only [oddFoldInnerFun]
    have hj₁ := j₁.isLt
    have hj₂ := j₂.isLt
    by_cases h1 : j₁.val = 0 <;> by_cases h2 : j₂.val = 0
    · rw [dite_eq_left h1, dite_eq_left h2]
      have hj12 : j₁ = j₂ := Fin.ext (by omega)
      subst hj12
      have hnot : ¬(pathGraph (b + 1)).Adj j₁ j₁ := (pathGraph (b + 1)).loopless.irrefl j₁
      simp only [boxProd_adj, hnot, false_and, and_true, false_or]
      rw [(horadamHeadSingleEmb (a := a) (b := b) (n := k + 1) ⟨0, ha1⟩).map_rel_iff,
        (horadamHeadSingleEmb (a := a) (b := b) (n := k)
          ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩).map_rel_iff]
    · rw [dite_eq_left h1, dite_eq_right h2]
      have hb1 : 1 ≤ b := by omega
      have hne : j₁ ≠ j₂ := Fin.ne_of_val_ne (by omega)
      have hadj_iff : (pathGraph (b + 1)).Adj j₁ j₂ ↔ j₂.val = 1 := by
        simp only [pathGraph_adj]; omega
      simp only [boxProd_adj, hne, hadj_iff, and_false, or_false]
      rw [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply,
        horadamCube_consSingle_adj_consPair_iff ha1 hb1]
      simp only [true_and, Fin.ext_iff]
      constructor
      · rintro ⟨hj2, heq⟩
        rw [← horadamHeadSingleEmb_apply ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₂] at heq
        have hw := (horadamHeadSingleEmb (a := a) (b := b) (n := k)
          ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩).injective heq
        exact ⟨by omega, hw⟩
      · rintro ⟨hj, rfl⟩
        exact ⟨by omega, horadamHeadSingleEmb_apply ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₁⟩
    · rw [dite_eq_right h1, dite_eq_left h2]
      have hb1 : 1 ≤ b := by omega
      have hne : j₁ ≠ j₂ := Fin.ne_of_val_ne (by omega)
      have hadj_iff : (pathGraph (b + 1)).Adj j₁ j₂ ↔ j₁.val = 1 := by
        simp only [pathGraph_adj]; omega
      simp only [boxProd_adj, hne, hadj_iff, and_false, or_false]
      rw [adj_comm, horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply,
        horadamCube_consSingle_adj_consPair_iff ha1 hb1]
      simp only [true_and, Fin.ext_iff]
      constructor
      · rintro ⟨hj1, heq⟩
        rw [← horadamHeadSingleEmb_apply ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₁] at heq
        have hw := ((horadamHeadSingleEmb (a := a) (b := b) (n := k)
          ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩).injective heq).symm
        exact ⟨by omega, hw⟩
      · rintro ⟨hj, rfl⟩
        exact ⟨by omega, horadamHeadSingleEmb_apply ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₁⟩
    · have hadj12 : (pathGraph b).Adj ⟨j₁.val - 1, by omega⟩ ⟨j₂.val - 1, by omega⟩ ↔
          (pathGraph (b + 1)).Adj j₁ j₂ := by
        simp only [pathGraph_adj]; omega
      have heq12 : (⟨j₁.val - 1, by omega⟩ : Fin b) = ⟨j₂.val - 1, by omega⟩ ↔ j₁ = j₂ := by
        simp only [Fin.ext_iff]; omega
      rw [dite_eq_right h1, dite_eq_right h2,
        ← headPairProd_eq ⟨j₁.val - 1, by omega⟩ w₁,
        ← headPairProd_eq ⟨j₂.val - 1, by omega⟩ w₂,
        (horadamHeadPairProdEmb a b (k + 1)).map_rel_iff, boxProd_adj, boxProd_adj]
      dsimp only
      rw [hadj12, heq12]

private def oddFoldEmb (a b k : ℕ) (ha1 : 1 ≤ a) :
    (pathGraph (b + 1) □ horadamCube a b (k + 1)) ↪g horadamCube a b (k + 4) :=
  (horadamHeadSingleEmb (a := a) (b := b) (n := k + 2) ⟨0, ha1⟩).comp
    (oddFoldInnerEmb a b k ha1)

private lemma oddFoldEmb_zero {a b k : ℕ} (ha1 : 1 ≤ a) (w : HoradamVertex a b (k + 1)) :
    oddFoldEmb a b k ha1 (⟨0, Nat.succ_pos b⟩, w) =
      horadamHeadSingleEmb ⟨0, ha1⟩ (horadamHeadSingleEmb ⟨0, ha1⟩
        (horadamHeadSingleEmb ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w)) := by
  change horadamHeadSingleEmb ⟨0, ha1⟩ (oddFoldInnerFun a b k ha1 (⟨0, Nat.succ_pos b⟩, w)) = _
  dsimp only [oddFoldInnerFun]
  rw [dite_eq_left (rfl : (0 : ℕ) = 0)]

private lemma oddFoldEmb_succ {a b k : ℕ} (ha1 : 1 ≤ a) (l : Fin b)
    (w : HoradamVertex a b (k + 1)) :
    oddFoldEmb a b k ha1 (⟨l.val + 1, by omega⟩, w) =
      horadamHeadSingleEmb ⟨0, ha1⟩ (horadamHeadPairEmb l w) := by
  change horadamHeadSingleEmb ⟨0, ha1⟩ (oddFoldInnerFun a b k ha1 (⟨l.val + 1, by omega⟩, w)) = _
  dsimp only [oddFoldInnerFun]
  have hne : (⟨l.val + 1, by omega⟩ : Fin (b + 1)).val ≠ 0 := by dsimp only; omega
  rw [dite_eq_right hne]
  rfl

private lemma fst_snd_mem_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : ¬p.Nil) : s(u, p.snd) ∈ p.edges := by
  cases p with
  | nil => exact False.elim (hp Walk.nil_nil)
  | cons _ _ => rw [Walk.snd_cons, Walk.edges_cons]; exact List.mem_cons_self

private lemma walk_map_comp_eq {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} (f : G₁ →g G₂) (g : G₂ →g G₃) (h : G₁ →g G₃)
    (heq : ∀ x, g (f x) = h x) {u v : V₁} (p : G₁.Walk u v) :
    ((p.map f).map g).copy (heq u) (heq v) = p.map h := by
  apply Walk.ext_support
  rw [Walk.support_copy, Walk.support_map, Walk.support_map, Walk.support_map, List.map_map]
  congr 1; funext x; exact heq x

private lemma isCycle_replaceSubpath {V : Type*} {H : SimpleGraph V} {a x y : V}
    {w₁ : H.Walk a x} {q : H.Walk x y} {w₂ : H.Walk y a} {q' : H.Walk x y}
    (hc : (w₁.append (q.append w₂)).IsCycle) (hq_nil : ¬q.Nil) (hq' : q'.IsPath)
    (hdisj : ∀ z ∈ q'.support, z ∈ (w₂.append w₁).support → z = x ∨ z = y)
    (hlen : 1 < q'.length ∨ 1 < (w₂.append w₁).length) :
    (q'.append (w₂.append w₁)).IsCycle := by
  have hnd := hc.support_nodup
  rw [Walk.tail_support_append, Walk.tail_support_append] at hnd
  have hyq : y ∈ q.support.tail := Walk.end_mem_tail_support hq_nil
  have hr : (w₂.append w₁).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, ← Walk.cons_tail_support w₂]
    simp only [List.nodup_append', List.nodup_cons] at hnd ⊢
    refine ⟨⟨fun hyw₂ ↦ hnd.2.1.2.2 hyq hyw₂, hnd.2.1.2.1⟩, hnd.1, fun z hz₂ hz₁ ↦ ?_⟩
    rcases List.mem_cons.mp hz₂ with rfl | hz₂'
    · exact hnd.2.2 hz₁ (List.mem_append_left _ hyq)
    · exact hnd.2.2 hz₁ (List.mem_append_right _ hz₂')
  refine hq'.isCycle_append hr (fun z hzq' hzr ↦ ?_) hlen
  rcases hdisj z (List.mem_of_mem_tail hzq') (List.mem_of_mem_tail hzr) with rfl | rfl
  · have hndq := hq'.support_nodup
    rw [← q'.cons_tail_support, List.nodup_cons] at hndq
    exact hndq.1 hzq'
  · have hndr := hr.support_nodup
    rw [← (w₂.append w₁).cons_tail_support, List.nodup_cons] at hndr
    exact hndr.1 hzr

/-! ### 3. Theorem 15 (`a` odd, `b` odd, `n = 3k - 1`) -/

private lemma exists_coreCycle_odd_odd {a b r : ℕ} (ha : Odd a) (ha1 : 1 ≤ a)
    (hb1 : 1 ≤ b) (hr_even : Fintype.card (HoradamVertex a b (r + 2)) % 2 = 0) :
    ∃ (v : HoradamVertex a b (r + 5)) (c : (horadamCube a b (r + 5)).Walk v v),
      c.IsCycle ∧
      (∀ z : HoradamVertex a b (r + 5),
        z ∈ c.support ↔
          (∃ w : HoradamVertex a b (r + 4), z = horadamHeadSingleEmb ⟨0, ha1⟩ w) ∨
          (∃ w : HoradamVertex a b (r + 3), z = horadamHeadPairEmb ⟨0, hb1⟩ w)) ∧
      (∀ e ∈ (horadamHamWalk a b (r + 3) ha1 hb1).edges,
        Sym2.map (horadamHeadPairEmb (⟨0, hb1⟩ : Fin b)).toHom e ∈ c.edges) ∧
      (∀ (ha3 : 3 ≤ a) {e : Sym2 (HoradamVertex a b (r + 2))},
        e ∈ (horadamHamWalk a b (r + 2) ha1 hb1).edges →
          Sym2.map
              ((horadamHeadSingleEmb (⟨0, ha1⟩ : Fin a)).toHom.comp
                ((horadamHeadSingleEmb (⟨0, ha1⟩ : Fin a)).toHom.comp
                  (horadamHeadSingleEmb (⟨a - 2, by omega⟩ : Fin a)).toHom)) e ∈ c.edges) := by
  have ha_mod : a % 2 = 1 := Nat.odd_iff.mp ha
  have hap1_even : (a + 1) % 2 = 0 := by omega
  let p₀ := horadamHamWalk a b (r + 2) ha1 hb1
  let p₁ := horadamHamWalk a b (r + 3) ha1 hb1
  have hp₀ : p₀.IsHamiltonian := horadamHamWalk_isHamiltonian a b (r + 2) ha1 hb1
  have hp₁ : p₁.IsHamiltonian := horadamHamWalk_isHamiltonian a b (r + 3) ha1 hb1
  have hne₁ : hamEnd a b (r + 3) ha1 hb1 ≠ hamStart a b (r + 3) ha1 hb1 :=
    (hamStart_ne_hamEnd ha1 hb1 (by omega) (Or.inl (by omega))).symm
  let cM₀ := boxProdEvenCycle p₁ hne₁ (a + 1) (by omega) hap1_even
  have hcM₀ := isHamiltonianCycle_boxProdEvenCycle hp₁ hne₁ (a + 1) (by omega) hap1_even
  let embM : (pathGraph (a + 1) □ horadamCube a b (r + 3)) ↪g horadamCube a b (r + 5) :=
    oddMidEmb a b (r + 2) ha1 hb1
  let cM := cM₀.map embM.toHom
  have hcM : cM.IsCycle := hcM₀.isCycle.map embM.injective
  obtain ⟨u₁, hu₁⟩ := exists_prefix_boxProdEvenCycle_row_zero hp₁.isPath hne₁ (a + 1)
    (by omega) hap1_even
  obtain ⟨rest, hrest⟩ :=
    exists_suffix_horadamHamWalk_reverse_headLast_odd (m := r + 1) ha1 hb1 ha_mod
  let klast : Fin a := ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩
  let emb04 : horadamCube a b (r + 4) ↪g horadamCube a b (r + 5) :=
    horadamHeadSingleEmb (a := a) (b := b) (n := r + 3) ⟨0, ha1⟩
  let emb03 : horadamCube a b (r + 3) ↪g horadamCube a b (r + 4) :=
    horadamHeadSingleEmb (a := a) (b := b) (n := r + 2) ⟨0, ha1⟩
  let embLast : horadamCube a b (r + 2) ↪g horadamCube a b (r + 3) :=
    horadamHeadSingleEmb (a := a) (b := b) (n := r + 1) klast
  let emb00 : horadamCube a b (r + 3) →g horadamCube a b (r + 5) :=
    emb04.toHom.comp emb03.toHom
  have hcomp_row0_pt :
      ∀ x, embM.toHom (⟨0, Nat.succ_pos a⟩, x) = emb00 x :=
    fun x ↦ oddMidEmb_lt ha1 hb1 (by dsimp only; omega) x
  have hcomp_row0 :
      ∀ x, embM (((pathGraph (a + 1)).boxProdRight (horadamCube a b (r + 3))
          ⟨0, Nat.succ_pos a⟩) x) = emb00 x :=
    fun x ↦ hcomp_row0_pt x
  have hq_end : emb00 (embLast.toHom (hamStart a b (r + 2) ha1 hb1)) =
      embM.toHom (⟨0, Nat.succ_pos a⟩, hamEnd a b (r + 3) ha1 hb1) := by
    rw [hcomp_row0_pt]
    change emb04 (emb03 (embLast (hamStart a b (r + 2) ha1 hb1))) =
      emb04 (emb03 (hamEnd a b (r + 3) ha1 hb1))
    congr 2
    rw [horadamHeadSingleEmb_apply]
    conv_rhs => rw [hamEnd_succ]
    split_ifs with h
    · omega
    · rfl
  let wLeft :=
    (u₁.map embM.toHom).append
      ((rest.map emb00).copy (hcomp_row0_pt (hamStart a b (r + 3) ha1 hb1)).symm rfl)
  let q := ((p₀.map embLast.toHom).map emb00).copy rfl hq_end
  have hcM_eq : cM = wLeft.append q := by
    apply Walk.ext_support
    dsimp only [cM, cM₀, wLeft, q]
    rw [hu₁, Walk.map_append, Walk.support_append, Walk.support_append, Walk.support_append]
    simp only [Walk.support_copy]
    have hp1_supp :
        ((p₁.reverse.boxProdRight (pathGraph (a + 1)) ⟨0, Nat.succ_pos a⟩).map embM.toHom).support =
          (p₁.reverse.map emb00).support := by
      have hbox := Walk.support_map
        ((pathGraph (a + 1)).boxProdRight (horadamCube a b (r + 3)) ⟨0, Nat.succ_pos a⟩).toHom
        p₁.reverse
      change (p₁.reverse.boxProdRight (pathGraph (a + 1)) ⟨0, Nat.succ_pos a⟩).support =
        p₁.reverse.support.map (Prod.mk ⟨0, Nat.succ_pos a⟩) at hbox
      rw [Walk.support_map, Walk.support_map, hbox, List.map_map]
      congr 1; funext x; exact hcomp_row0_pt x
    rw [hp1_supp, hrest, Walk.map_append, Walk.support_append]
    simp only [Walk.support_copy, Walk.support_map, List.append_assoc]
    rw [List.tail_append_of_ne_nil (by simp [Walk.support_ne_nil])]
  have hcM_sub : (wLeft.append (q.append Walk.nil)).IsCycle := by
    rw [Walk.append_nil]; exact hcM_eq ▸ hcM
  have hq_nil : ¬q.Nil := by
    dsimp only [q]
    rw [Walk.not_nil_iff_lt_length, Walk.length_copy, Walk.length_map, Walk.length_map]
    exact one_le_length_horadamHamWalk ha1 hb1 (by omega)
  let embF : (pathGraph (b + 1) □ horadamCube a b (r + 2)) ↪g horadamCube a b (r + 5) :=
    oddFoldEmb a b (r + 1) ha1
  have hfold_s : embF (⟨0, Nat.succ_pos b⟩, hamEnd a b (r + 2) ha1 hb1) =
      emb00 (embLast.toHom (hamEnd a b (r + 2) ha1 hb1)) := oddFoldEmb_zero ha1 _
  have hfold_t : embF (⟨0, Nat.succ_pos b⟩, hamStart a b (r + 2) ha1 hb1) =
      embM.toHom (⟨0, Nat.succ_pos a⟩, hamEnd a b (r + 3) ha1 hb1) :=
    (oddFoldEmb_zero ha1 _).trans hq_end
  let q' := ((boxProdPathFold b p₀).map embF.toHom).copy hfold_s hfold_t
  have hq' : q'.IsPath := by
    rw [Walk.isPath_copy]
    exact (isHamiltonian_boxProdPathFold b hp₀ hr_even).isPath.map embF.injective
  have hlen_p0 : p₀.length % 2 = 1 := by
    have hpos : 0 < Fintype.card (HoradamVertex a b (r + 2)) :=
      Fintype.card_pos_iff.mpr ⟨hamEnd a b (r + 2) ha1 hb1⟩
    rw [hp₀.length_eq]; omega
  have hq'_len : 1 < q'.length := by
    rw [Walk.length_copy, Walk.length_map]
    have := length_boxProdPathFold_ge hb1 p₀ hlen_p0
    omega
  have hdisj_rep :
      ∀ z ∈ q'.support, z ∈ (Walk.nil.append wLeft).support →
        z = emb00 (embLast.toHom (hamEnd a b (r + 2) ha1 hb1)) ∨
        z = embM.toHom (⟨0, Nat.succ_pos a⟩, hamEnd a b (r + 3) ha1 hb1) := by
    intro z hzq' hzw
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hzq'
    obtain ⟨⟨j, w⟩, _, rfl⟩ := hzq'
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, Nat.succ_pos b⟩ := Fin.ext hj0
      subst hj_eq
      have hmem_q : embF (⟨0, Nat.succ_pos b⟩, w) ∈ q.support := by
        dsimp only [q]
        rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.mem_map]
        refine ⟨embLast w, List.mem_map_of_mem (hp₀.mem_support w), (oddFoldEmb_zero ha1 w).symm⟩
      exact mem_endpoints_of_isCycle_append_append hcM_sub hmem_q hzw
    · exfalso
      have hz_cM : embF (j, w) ∈ cM.support := by
        rw [hcM_eq, Walk.mem_support_append_iff]; left
        change embF (j, w) ∈ (Walk.nil.append wLeft).support at hzw
        simpa only [Walk.nil_append] using hzw
      rw [Walk.support_map, List.mem_map] at hz_cM
      obtain ⟨⟨i, w'⟩, _, hi⟩ := hz_cM
      have hj_eq : j = ⟨(j.val - 1) + 1, by have := j.isLt; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      change embM (i, w') = embF (j, w) at hi
      rw [hj_eq, oddFoldEmb_succ ha1 ⟨j.val - 1, by have := j.isLt; omega⟩] at hi
      by_cases hia : i.val < a
      · rw [oddMidEmb_lt ha1 hb1 hia, horadamHeadSingleEmb_eq_iff] at hi
        exact headSingle_ne_headPair ⟨i.val, hia⟩ w' ⟨j.val - 1, by have := j.isLt; omega⟩ w hi.2
      · have hi_eq : i = ⟨a, Nat.lt_succ_self a⟩ :=
          Fin.ext (by have := i.isLt; dsimp only; omega)
        rw [hi_eq, oddMidEmb_last] at hi
        exact headSingle_ne_headPair ⟨0, ha1⟩ _ ⟨0, hb1⟩ w' hi.symm
  let c := q'.append wLeft
  have hc : c.IsCycle := by
    have hrep := isCycle_replaceSubpath hcM_sub hq_nil hq' hdisj_rep (Or.inl hq'_len)
    rwa [Walk.nil_append] at hrep
  refine ⟨_, c, hc, ?_, ?_, ?_⟩
  · intro z
    constructor
    · intro hz
      dsimp only [c] at hz
      rw [Walk.mem_support_append_iff] at hz
      rcases hz with hq'm | hwm
      · rw [Walk.support_copy, Walk.support_map, List.mem_map] at hq'm
        obtain ⟨⟨j, w⟩, _, rfl⟩ := hq'm
        exact Or.inl ⟨oddFoldInnerEmb a b (r + 1) ha1 (j, w), rfl⟩
      · have hz_cM : z ∈ cM.support := by
          rw [hcM_eq, Walk.mem_support_append_iff]; exact Or.inl hwm
        rw [Walk.support_map, List.mem_map] at hz_cM
        obtain ⟨⟨i, w⟩, _, rfl⟩ := hz_cM
        by_cases hia : i.val < a
        · exact Or.inl ⟨horadamHeadSingleEmb ⟨i.val, hia⟩ w, oddMidEmb_lt ha1 hb1 hia w⟩
        · have hi_eq : i = ⟨a, Nat.lt_succ_self a⟩ :=
            Fin.ext (by have := i.isLt; dsimp only; omega)
          rw [hi_eq]
          change (∃ w₁, embM (⟨a, Nat.lt_succ_self a⟩, w) = _) ∨
            ∃ w₁, embM (⟨a, Nat.lt_succ_self a⟩, w) = _
          rw [oddMidEmb_last]
          exact Or.inr ⟨w, rfl⟩
    · rintro (⟨w, rfl⟩ | ⟨w, rfl⟩)
      · rcases horadamVertex_exists_cons a b (r + 2) w with ⟨i, w', rfl⟩ | ⟨l, w', rfl⟩
        · have hz_cM : horadamHeadSingleEmb ⟨0, ha1⟩ (horadamHeadSingleEmb i w') ∈ cM.support := by
            rw [Walk.support_map, List.mem_map]
            refine ⟨(⟨i.val, by omega⟩, w'), hcM₀.mem_support (⟨i.val, by omega⟩, w'), ?_⟩
            change embM (⟨i.val, by omega⟩, w') = _
            rw [oddMidEmb_lt ha1 hb1 (by dsimp only; exact i.isLt), horadamHeadSingleEmb_apply]
          rw [hcM_eq, Walk.mem_support_append_iff] at hz_cM
          dsimp only [c]
          rw [Walk.mem_support_append_iff]
          rcases hz_cM with hwl | hq
          · exact Or.inr (by simpa only [horadamHeadSingleEmb_apply] using hwl)
          · left
            dsimp only [q] at hq
            rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.mem_map] at hq
            obtain ⟨u, hu_mem, hEq⟩ := hq
            rw [List.mem_map] at hu_mem
            obtain ⟨w'', hw'', rfl⟩ := hu_mem
            rw [Walk.support_copy, Walk.support_map, List.mem_map]
            refine ⟨(⟨0, Nat.succ_pos b⟩, w''),
              (mem_support_boxProdPathFold b p₀ hlen_p0 (⟨0, Nat.succ_pos b⟩, w'')).mpr hw'', ?_⟩
            change embF (⟨0, Nat.succ_pos b⟩, w'') = _
            rw [oddFoldEmb_zero ha1, ← horadamHeadSingleEmb_apply i w']
            exact hEq
        · dsimp only [c]
          rw [Walk.mem_support_append_iff]
          left
          rw [Walk.support_copy, Walk.support_map, List.mem_map]
          refine ⟨(⟨l.val + 1, by omega⟩, w'),
            (mem_support_boxProdPathFold b p₀ hlen_p0 (⟨l.val + 1, by omega⟩, w')).mpr
              (hp₀.mem_support w'), ?_⟩
          change embF (⟨l.val + 1, by omega⟩, w') = _
          rw [oddFoldEmb_succ ha1 l, horadamHeadPairEmb_apply]
      · have hz_cM : horadamHeadPairEmb ⟨0, hb1⟩ w ∈ cM.support := by
          rw [Walk.support_map, List.mem_map]
          refine ⟨(⟨a, Nat.lt_succ_self a⟩, w), hcM₀.mem_support (⟨a, Nat.lt_succ_self a⟩, w), ?_⟩
          change embM (⟨a, Nat.lt_succ_self a⟩, w) = _
          exact oddMidEmb_last ha1 hb1 w
        rw [hcM_eq, Walk.mem_support_append_iff] at hz_cM
        dsimp only [c]
        rw [Walk.mem_support_append_iff]
        rcases hz_cM with hwl | hq
        · exact Or.inr hwl
        · left
          dsimp only [q] at hq
          rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.mem_map] at hq
          obtain ⟨u, hu_mem, hEq⟩ := hq
          rw [List.mem_map] at hu_mem
          obtain ⟨w'', hw'', rfl⟩ := hu_mem
          rw [Walk.support_copy, Walk.support_map, List.mem_map]
          refine ⟨(⟨0, Nat.succ_pos b⟩, w''),
            (mem_support_boxProdPathFold b p₀ hlen_p0 (⟨0, Nat.succ_pos b⟩, w'')).mpr hw'', ?_⟩
          change embF (⟨0, Nat.succ_pos b⟩, w'') = _
          rw [oddFoldEmb_zero ha1]; exact hEq
  · intro e he
    have he_last :=
      mem_edges_boxProdEvenCycle_row_last hp₁.isPath hne₁ (a + 1) (by omega) hap1_even he
    have hmap := mem_edges_map_of_mem embM.toHom he_last
    rw [Sym2.map_map] at hmap
    have hcomp :
        embM.toHom ∘ ((pathGraph (a + 1)).boxProdRight (horadamCube a b (r + 3))
          ⟨a + 1 - 1, by omega⟩) =
          (horadamHeadPairEmb (⟨0, hb1⟩ : Fin b)).toHom := by
      funext w
      change embM (⟨a + 1 - 1, by omega⟩, w) = horadamHeadPairEmb ⟨0, hb1⟩ w
      exact oddMidEmb_last ha1 hb1 w
    dsimp only [cM] at hcM_eq
    rw [hcomp, hcM_eq, Walk.edges_append, List.mem_append] at hmap
    rcases hmap with hwl | hq
    · dsimp only [c]
      rw [Walk.edges_append, List.mem_append]
      exact Or.inr hwl
    · exfalso
      induction e using Sym2.ind with
      | h u v =>
        rw [Sym2.map_mk] at hq
        have hu_q := Walk.fst_mem_support_of_mem_edges q hq
        dsimp only [q] at hu_q
        rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.mem_map] at hu_q
        obtain ⟨_, _, hw⟩ := hu_q
        exact headSingle_ne_headPair ⟨0, ha1⟩ _ ⟨0, hb1⟩ u hw
  · intro ha3 e he
    have he1 :
        Sym2.map (horadamHeadSingleEmb (⟨a - 2, by omega⟩ : Fin a)).toHom e ∈ p₁.edges :=
      mem_edges_horadamHamWalk_headSingle ha1 hb1 ⟨a - 2, by omega⟩ he
    have he_row0 :=
      mem_edges_boxProdEvenCycle_row_zero hp₁.isPath hne₁ (a + 1) (by omega) hap1_even he1
    have hmap := mem_edges_map_of_mem embM.toHom he_row0
    rw [Sym2.map_map] at hmap
    have hcomp :
        embM.toHom ∘ ((pathGraph (a + 1)).boxProdRight (horadamCube a b (r + 3))
          ⟨0, Nat.succ_pos a⟩) = emb00 := by
      funext w; exact hcomp_row0 w
    rw [hcomp] at hmap
    have he_cM_eq :
        Sym2.map
            ((horadamHeadSingleEmb (⟨0, ha1⟩ : Fin a)).toHom.comp
              ((horadamHeadSingleEmb (⟨0, ha1⟩ : Fin a)).toHom.comp
                (horadamHeadSingleEmb (⟨a - 2, by omega⟩ : Fin a)).toHom)) e =
          Sym2.map emb00 (Sym2.map (horadamHeadSingleEmb (⟨a - 2, by omega⟩ : Fin a)).toHom e) := by
      rw [Sym2.map_map]; rfl
    rw [he_cM_eq]
    dsimp only [cM] at hcM_eq
    rw [hcM_eq, Walk.edges_append, List.mem_append] at hmap
    rcases hmap with hwl | hq
    · dsimp only [c]
      rw [Walk.edges_append, List.mem_append]
      exact Or.inr hwl
    · exfalso
      induction e using Sym2.ind with
      | h u v =>
        simp only [Sym2.map_mk] at hq
        have hu_q := Walk.fst_mem_support_of_mem_edges q hq
        dsimp only [q] at hu_q
        rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.mem_map] at hu_q
        obtain ⟨u', hu', hw⟩ := hu_q
        rw [List.mem_map] at hu'
        obtain ⟨w, _, rfl⟩ := hu'
        change emb04 (emb03 (embLast w)) =
          emb04 (emb03 (horadamHeadSingleEmb ⟨a - 2, by omega⟩ u)) at hw
        rw [horadamHeadSingleEmb_eq_iff, horadamHeadSingleEmb_eq_iff,
          horadamHeadSingleEmb_eq_iff] at hw
        have hfst := congrArg Fin.val hw.2.2.1
        dsimp only [klast] at hfst
        omega

private lemma isHamiltonian_horadamCube_odd_odd_aux {a b m : ℕ} (ha : Odd a) (hb : Odd b)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hm2 : 2 ≤ m) (hm3 : m % 3 = 2) :
    (horadamCube a b (m + 3)).IsHamiltonian := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have hr_even : Fintype.card (HoradamVertex a b (r + 2)) % 2 = 0 := by
    rw [card_horadamVertex, horadamCount_mod_two_odd_odd (Nat.odd_iff.mp ha) (Nat.odd_iff.mp hb)]
    simp [hm3]
  obtain ⟨v₀, c₀, hc₀, hsupp₀, hrowA₀, hrowA2₀⟩ :=
    exists_coreCycle_odd_odd ha ha1 hb1 hr_even
  let p₁ := horadamHamWalk a b (r + 3) ha1 hb1
  let p₂ := horadamHamWalk a b (r + 4) ha1 hb1
  have hp₁ : p₁.IsHamiltonian := horadamHamWalk_isHamiltonian a b (r + 3) ha1 hb1
  have hp₂ : p₂.IsHamiltonian := horadamHamWalk_isHamiltonian a b (r + 4) ha1 hb1
  have hne₁ : hamEnd a b (r + 3) ha1 hb1 ≠ hamStart a b (r + 3) ha1 hb1 :=
    (hamStart_ne_hamEnd ha1 hb1 (by omega) (Or.inl (by omega))).symm
  have hne₂ : hamEnd a b (r + 4) ha1 hb1 ≠ hamStart a b (r + 4) ha1 hb1 :=
    (hamStart_ne_hamEnd ha1 hb1 (by omega) (Or.inl (by omega))).symm
  have stepA :
      ∃ (v₁ : HoradamVertex a b (r + 5)) (c₁ : (horadamCube a b (r + 5)).Walk v₁ v₁),
        c₁.IsCycle ∧
        (∀ z : HoradamVertex a b (r + 5),
          z ∈ c₁.support ↔
            (∃ (x : Fin a) (w : HoradamVertex a b (r + 4)), z = horadamHeadSingleEmb x w) ∨
            (∃ w : HoradamVertex a b (r + 3), z = horadamHeadPairEmb ⟨0, hb1⟩ w)) ∧
        (∀ e ∈ p₁.edges,
          Sym2.map (horadamHeadPairEmb (⟨0, hb1⟩ : Fin b)).toHom e ∈ c₁.edges) := by
    by_cases ha3 : 3 ≤ a
    · have ham1_even : (a - 1) % 2 = 0 := by have := Nat.odd_iff.mp ha; omega
      let g₁₀ := boxProdEvenCycle p₂ hne₂ (a - 1) (by omega) ham1_even
      have hg₁₀ := isHamiltonianCycle_boxProdEvenCycle hp₂ hne₂ (a - 1) (by omega) ham1_even
      let embG₁ : (pathGraph (a - 1) □ horadamCube a b (r + 4)) ↪g horadamCube a b (r + 5) :=
        (horadamHeadSingleProdEmb a b (r + 3)).comp
          (boxProdEmbLeft (pathGraphShiftEmb 1 (a - 1) a (by omega)) (horadamCube a b (r + 4)))
      let g₁ := g₁₀.map embG₁.toHom
      have hg₁ : g₁.IsCycle := hg₁₀.isCycle.map embG₁.injective
      have hg₁_app : ∀ (i : Fin (a - 1)) w,
          embG₁ (i, w) = horadamHeadSingleEmb ⟨1 + i.val, by omega⟩ w := fun i w ↦ by
        change horadamHeadSingleProdEmb a b (r + 3) (⟨1 + i.val, by omega⟩, w) = _
        rw [headSingleProd_eq]
      let u_sub := horadamAllLast a b (r + 2) ha1
      let v_sub := horadamAllLastFlip a b (r + 2) (by omega : 2 ≤ a) (by omega)
      have he_p0 : s(u_sub, v_sub) ∈ (horadamHamWalk a b (r + 2) ha1 hb1).edges := by
        rw [← horadamCanonEdge_def a b (r + 2) (by omega : 2 ≤ a) (by omega)]
        exact horadamCanonEdge_mem_edges_horadamHamWalk (by omega : 2 ≤ a) hb1
          (by omega : 1 ≤ r + 2)
      let emb04 := horadamHeadSingleEmb (a := a) (b := b) (n := r + 3) ⟨0, ha1⟩
      let emb03 := horadamHeadSingleEmb (a := a) (b := b) (n := r + 2) ⟨0, ha1⟩
      let embA2 := horadamHeadSingleEmb (a := a) (b := b) (n := r + 1) ⟨a - 2, by omega⟩
      have he_c0 : s(emb04 (emb03 (embA2 u_sub)), emb04 (emb03 (embA2 v_sub))) ∈ c₀.edges := by
        have h := hrowA2₀ ha3 he_p0
        rw [Sym2.map_mk] at h
        exact h
      have he_p2 : s(emb03 (embA2 u_sub), emb03 (embA2 v_sub)) ∈ p₂.edges := by
        have h1 := mem_edges_horadamHamWalk_headSingle ha1 hb1 ⟨a - 2, by omega⟩ he_p0
        have h2 := mem_edges_horadamHamWalk_headSingle ha1 hb1 ⟨0, ha1⟩ h1
        rw [Sym2.map_mk, Sym2.map_mk] at h2
        exact h2
      have he_g10 := mem_edges_boxProdEvenCycle_row_zero hp₂.isPath hne₂ (a - 1) (by omega)
        ham1_even he_p2
      let x₁ := emb04 (emb03 (embA2 u_sub))
      let y₁ := emb04 (emb03 (embA2 v_sub))
      let x₂ := embG₁ (⟨0, by omega⟩, emb03 (embA2 u_sub))
      let y₂ := embG₁ (⟨0, by omega⟩, emb03 (embA2 v_sub))
      have he_g1 : s(x₂, y₂) ∈ g₁.edges := mem_edges_map_pair embG₁.toHom he_g10
      have hadj : ∀ w : HoradamVertex a b (r + 4),
          (horadamCube a b (r + 5)).Adj (emb04 w) (embG₁ (⟨0, by omega⟩, w)) := fun w ↦ by
        rw [hg₁_app, ← headSingleProd_eq ⟨0, ha1⟩ w, ← headSingleProd_eq ⟨1 + 0, by omega⟩ w,
          (horadamHeadSingleProdEmb a b (r + 3)).map_rel_iff, boxProd_adj]
        exact Or.inl ⟨pathGraph_adj.mpr (Or.inl (by simp)), rfl⟩
      have hdisj : c₀.support.Disjoint g₁.support := by
        intro z hz₀ hz₁
        rw [Walk.support_map, List.mem_map] at hz₁
        obtain ⟨⟨i, w⟩, _, rfl⟩ := hz₁
        change embG₁ (i, w) ∈ c₀.support at hz₀
        rw [hg₁_app] at hz₀
        rcases (hsupp₀ _).mp hz₀ with ⟨w', hw'⟩ | ⟨w', hw'⟩
        · rw [horadamHeadSingleEmb_eq_iff] at hw'
          have hfst := congrArg Fin.val hw'.1
          dsimp only at hfst
          omega
        · exact headSingle_ne_headPair _ _ _ _ hw'
      let c₁ := spliceDisjointCycles c₀ hc₀ g₁ hg₁ he_c0 he_g1
        (hadj (emb03 (embA2 u_sub))) (hadj (emb03 (embA2 v_sub)))
      refine ⟨x₁, c₁, isCycle_spliceDisjointCycles c₀ hc₀ g₁ hg₁ hdisj he_c0 he_g1
          (hadj (emb03 (embA2 u_sub))) (hadj (emb03 (embA2 v_sub))), ?_, ?_⟩
      · intro z
        rw [mem_support_spliceDisjointCycles_iff c₀ hc₀ g₁ hg₁ he_c0 he_g1
          (hadj (emb03 (embA2 u_sub))) (hadj (emb03 (embA2 v_sub))), hsupp₀]
        constructor
        · rintro ((⟨w, rfl⟩ | ⟨w, rfl⟩) | hzg)
          · exact Or.inl ⟨⟨0, ha1⟩, w, rfl⟩
          · exact Or.inr ⟨w, rfl⟩
          · rw [Walk.support_map, List.mem_map] at hzg
            obtain ⟨⟨i, w⟩, _, rfl⟩ := hzg
            exact Or.inl ⟨⟨1 + i.val, by omega⟩, w, hg₁_app i w⟩
        · rintro (⟨x, w, rfl⟩ | ⟨w, rfl⟩)
          · by_cases hx0 : x.val = 0
            · left; left; exact ⟨w, by congr 2; exact Fin.ext hx0⟩
            · right
              rw [Walk.support_map, List.mem_map]
              refine ⟨(⟨x.val - 1, by have := x.isLt; omega⟩, w),
                hg₁₀.mem_support (⟨x.val - 1, by have := x.isLt; omega⟩, w), ?_⟩
              change embG₁ (⟨x.val - 1, by have := x.isLt; omega⟩, w) = _
              rw [hg₁_app]; congr 2; exact Fin.ext (by dsimp only; omega)
          · left; right; exact ⟨w, rfl⟩
      · intro e he
        refine mem_edges_spliceDisjointCycles_left c₀ hc₀ g₁ hg₁ he_c0 he_g1
          (hadj (emb03 (embA2 u_sub))) (hadj (emb03 (embA2 v_sub))) (hrowA₀ e he) ?_
        intro heq
        induction e using Sym2.ind with
        | h u v =>
          rw [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨hl, _⟩ | ⟨hl, _⟩ <;>
            exact headSingle_ne_headPair ⟨0, ha1⟩ _ ⟨0, hb1⟩ _ hl.symm
    · have ha1_eq : a = 1 := by have := Nat.odd_iff.mp ha; omega
      refine ⟨v₀, c₀, hc₀, fun z ↦ ?_, hrowA₀⟩
      rw [hsupp₀]
      constructor
      · rintro (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · exact Or.inl ⟨⟨0, ha1⟩, w, rfl⟩
        · exact Or.inr ⟨w, rfl⟩
      · rintro (⟨x, w, rfl⟩ | ⟨w, rfl⟩)
        · left; have := x.isLt; exact ⟨w, by congr 2; exact Fin.ext (by omega)⟩
        · right; exact ⟨w, rfl⟩
  obtain ⟨v₁, c₁, hc₁, hsupp₁, hrowA₁⟩ := stepA
  by_cases hb3 : 3 ≤ b
  · have hbm1_even : (b - 1) % 2 = 0 := by have := Nat.odd_iff.mp hb; omega
    let g₂₀ := boxProdEvenCycle p₁ hne₁ (b - 1) (by omega) hbm1_even
    have hg₂₀ := isHamiltonianCycle_boxProdEvenCycle hp₁ hne₁ (b - 1) (by omega) hbm1_even
    let embG₂ : (pathGraph (b - 1) □ horadamCube a b (r + 3)) ↪g horadamCube a b (r + 5) :=
      (horadamHeadPairProdEmb a b (r + 3)).comp
        (boxProdEmbLeft (pathGraphShiftEmb 1 (b - 1) b (by omega)) (horadamCube a b (r + 3)))
    let g₂ := g₂₀.map embG₂.toHom
    have hg₂ : g₂.IsCycle := hg₂₀.isCycle.map embG₂.injective
    have hg₂_app : ∀ (j : Fin (b - 1)) w,
        embG₂ (j, w) = horadamHeadPairEmb ⟨1 + j.val, by omega⟩ w := fun j w ↦ by
      change horadamHeadPairProdEmb a b (r + 3) (⟨1 + j.val, by omega⟩, w) = _
      rw [headPairProd_eq]
    have hp₁_nil : ¬p₁.Nil := by
      rw [Walk.not_nil_iff_lt_length]
      exact one_le_length_horadamHamWalk ha1 hb1 (by omega)
    have he_p1 : s(hamEnd a b (r + 3) ha1 hb1, p₁.snd) ∈ p₁.edges :=
      fst_snd_mem_edges p₁ hp₁_nil
    have he_c1 :
        s(horadamHeadPairEmb ⟨0, hb1⟩ (hamEnd a b (r + 3) ha1 hb1),
            horadamHeadPairEmb ⟨0, hb1⟩ p₁.snd) ∈ c₁.edges := by
      have h := hrowA₁ s(hamEnd a b (r + 3) ha1 hb1, p₁.snd) he_p1
      rw [Sym2.map_mk] at h
      exact h
    have he_g20 :=
      mem_edges_boxProdEvenCycle_row_zero hp₁.isPath hne₁ (b - 1) (by omega) hbm1_even he_p1
    let x₁ := horadamHeadPairEmb (⟨0, hb1⟩ : Fin b) (hamEnd a b (r + 3) ha1 hb1)
    let y₁ := horadamHeadPairEmb (⟨0, hb1⟩ : Fin b) p₁.snd
    let x₂ := embG₂ (⟨0, by omega⟩, hamEnd a b (r + 3) ha1 hb1)
    let y₂ := embG₂ (⟨0, by omega⟩, p₁.snd)
    have he_g2 : s(x₂, y₂) ∈ g₂.edges := mem_edges_map_pair embG₂.toHom he_g20
    have hadj : ∀ w : HoradamVertex a b (r + 3),
        (horadamCube a b (r + 5)).Adj (horadamHeadPairEmb ⟨0, hb1⟩ w)
          (embG₂ (⟨0, by omega⟩, w)) := fun w ↦ by
      rw [hg₂_app, ← headPairProd_eq ⟨0, hb1⟩ w, ← headPairProd_eq ⟨1 + 0, by omega⟩ w,
        (horadamHeadPairProdEmb a b (r + 3)).map_rel_iff, boxProd_adj]
      exact Or.inl ⟨pathGraph_adj.mpr (Or.inl (by simp)), rfl⟩
    have hdisj : c₁.support.Disjoint g₂.support := by
      intro z hz₁ hz₂
      rw [Walk.support_map, List.mem_map] at hz₂
      obtain ⟨⟨j, w⟩, _, rfl⟩ := hz₂
      change embG₂ (j, w) ∈ c₁.support at hz₁
      rw [hg₂_app] at hz₁
      rcases (hsupp₁ _).mp hz₁ with ⟨x, w', hw'⟩ | ⟨w', hw'⟩
      · exact headSingle_ne_headPair x w' _ w hw'.symm
      · rw [horadamHeadPairEmb_eq_iff] at hw'
        have hfst := congrArg Fin.val hw'.1
        dsimp only at hfst
        omega
    have hcover : ∀ z : HoradamVertex a b (r + 5), z ∈ c₁.support ∨ z ∈ g₂.support := by
      intro z
      rcases horadamVertex_exists_cons a b (r + 3) z with ⟨x, w, rfl⟩ | ⟨y, w, rfl⟩
      · left; exact (hsupp₁ _).mpr (Or.inl ⟨x, w, (horadamHeadSingleEmb_apply x w).symm⟩)
      · by_cases hy0 : y.val = 0
        · have hy_eq : y = ⟨0, hb1⟩ := Fin.ext hy0
          subst hy_eq
          left; exact (hsupp₁ _).mpr (Or.inr ⟨w, (horadamHeadPairEmb_apply _ w).symm⟩)
        · right
          rw [Walk.support_map, List.mem_map]
          refine ⟨(⟨y.val - 1, by have := y.isLt; omega⟩, w),
            hg₂₀.mem_support (⟨y.val - 1, by have := y.isLt; omega⟩, w), ?_⟩
          change embG₂ (⟨y.val - 1, by have := y.isLt; omega⟩, w) = _
          rw [hg₂_app]
          have hy_eq : (⟨1 + (y.val - 1), by have := y.isLt; omega⟩ : Fin b) = y :=
            Fin.ext (by dsimp only; omega)
          rw [hy_eq, horadamHeadPairEmb_apply]
    exact (isHamiltonianCycle_spliceDisjointCycles c₁ hc₁ g₂ hg₂ hdisj hcover
      he_c1 he_g2 (hadj (hamEnd a b (r + 3) ha1 hb1)) (hadj p₁.snd)).isHamiltonian
  · have hb1_eq : b = 1 := by have := Nat.odd_iff.mp hb; omega
    refine (Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
      ⟨hc₁, fun z ↦ ?_⟩).isHamiltonian
    rw [hsupp₁]
    rcases horadamVertex_exists_cons a b (r + 3) z with ⟨x, w, rfl⟩ | ⟨y, w, rfl⟩
    · exact Or.inl ⟨x, w, (horadamHeadSingleEmb_apply x w).symm⟩
    · have hy0 : y = ⟨0, hb1⟩ := Fin.ext (by have := y.isLt; omega)
      subst hy0
      exact Or.inr ⟨w, (horadamHeadPairEmb_apply _ w).symm⟩

/-- **Theorem 15**: When `a` and `b` are odd and `2 ≤ k`, the Horadam cube
$\Pi^{a,b}_{3k - 1}$ is Hamiltonian. -/
theorem isHamiltonian_horadamCube_odd_odd {a b k : ℕ} (ha : Odd a) (hb : Odd b) (hk : 2 ≤ k) :
    (horadamCube a b (3 * k - 1)).IsHamiltonian := by
  have ha1 : 1 ≤ a := by obtain ⟨t, rfl⟩ := ha; omega
  have hb1 : 1 ≤ b := by obtain ⟨t, rfl⟩ := hb; omega
  have hm_eq : 3 * k - 1 = (3 * k - 4) + 3 := by omega
  rw [hm_eq]
  exact isHamiltonian_horadamCube_odd_odd_aux ha hb ha1 hb1 (by omega) (by omega)

end Papers.arxiv_2410_03193
