module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_08415.MinimalDFA
public import Papers.arxiv_2404_08415.TreeBijections

/-!
# Minimal Finite DFA Bijection and Enumeration (`prop:minimalDFAs`)

This module completes the proof of Proposition 11 and Table 3 from Section 2 of Manosij Ghosh
Dastidar and Michael Wallner,
*Asymptotics of relaxed $k$-ary trees* (`arXiv:2404.08415v1`), constructing the canonical bijection
between isomorphism classes of `(n + 1)`-state minimal finite DFAs recognizing finite languages over
`Fin k` (`k ≥ 2`) and automatic $B$-paths ending at `((k - 1) * n, n)`, and deducing the exact
bivariate recurrence enumeration formula `(Fintype.card (MinimalFiniteDFAIsoClass k n) : ℤ) =
dfaPathCount k (((k - 1) * n : ℕ) : ℤ) n`.

## Main declarations

- `postorderMinimalDFATreeEquivHorizColored`: bijection between `PostorderMinimalDFATree k n`
  and validly colored horizontally $k$-decorated paths ending at `((k - 1) * n, n)`.
- `postorderMinimalDFATreeEquivAutomaticBPathAt`: bijection between `PostorderMinimalDFATree k n`
  and `AutomaticBPathAt k ((k - 1) * n) n`.
- `minimalFiniteDFAIsoClassEquivAutomaticBPathAt`: bijection between isomorphism classes of
  `(n + 1)`-state minimal DFAs over `Fin k` (`k ≥ 2`) and `AutomaticBPathAt k ((k - 1) * n) n`.
- `card_minimalFiniteDFAIsoClass`: Proposition 11, proving that the
  number of `(n + 1)`-state minimal DFAs accepting a finite language over a $k$-letter alphabet
  (`k ≥ 2`) equals `dfaPathCount k (((k - 1) * n : ℕ) : ℤ) n`.
- `card_minimalFiniteDFAIsoClass_two_zero`, `card_minimalFiniteDFAIsoClass_two_one`,
  `card_minimalFiniteDFAIsoClass_two_two`, `card_minimalFiniteDFAIsoClass_two_three`,
  `card_minimalFiniteDFAIsoClass_three_two`: Table 3 verification witnesses.

## Source correspondence

- Section 2 (`\label{prop:minimalDFAs}`, `main.tex:462--495`): bijection
  between minimal DFAs recognizing finite languages over a $k$-letter alphabet with `n + 1` states
  and automatic $B$-paths ending at `((k - 1) * n, n)`, and concrete counts matching Table 3.

## Formalization notes

None in this module (the boundary-condition note for `\label{prop:minimalDFAs}` is recorded in
`Papers/arxiv_2404_08415/AutomaticPaths.lean` and under `## Formalization Notes` in
`Papers/arxiv_2404_08415/README.md`).
-/

public section

namespace Papers.arxiv_2404_08415

private def ofFnBoolEquiv (n : ℕ) :
    (Fin n → Bool) ≃ { bs : List Bool // bs.length = n } where
  toFun col := ⟨List.ofFn col, List.length_ofFn⟩
  invFun bs := fun i ↦ bs.1[i.1]'(bs.2.symm ▸ i.2)
  left_inv col := funext fun i ↦ by simp
  right_inv bs := Subtype.ext <| List.ext_getElem (by simp [bs.2]) fun i hi _ ↦ by simp

private theorem map_finRange_eq_ofFn {α : Type*} (n : ℕ) (f : Fin n → α) :
    (List.finRange n).map f = List.ofFn f :=
  List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp

/-- Bijection (`2 ≤ k`) between acceptance-colored canonical postorder relaxed `k`-ary trees
`PostorderMinimalDFATree k n` and validly colored horizontally `k`-decorated paths ending at
`((k - 1) * n, n)`. -/
noncomputable def postorderMinimalDFATreeEquivHorizColored {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    PostorderMinimalDFATree k n ≃
      { pc : HorizDecoratedPathAt k ((k - 1) * n) n × { bs : List Bool // bs.length = n } //
          IsValidBEmitted k ((evalPathStack k pc.1.steps).2.zip pc.2.1) } :=
  Equiv.subtypeEquiv
    (Equiv.prodCongr (postorderRelaxedTreeEquivHorizDecoratedPath hk n) (ofFnBoolEquiv n))
    fun ⟨P, col⟩ ↦ by
      change ((∀ i : Fin n, ¬ (P.1.children i.succ = List.replicate k 0 ∧ col i = false)) ∧
          Function.Injective (fun i : Fin n ↦ (P.1.children i.succ, col i))) ↔
        IsValidBEmitted k
          ((evalPathStack k (postorderRelaxedTreeEquivHorizDecoratedPath hk n P).steps).2.zip
            (List.ofFn col))
      rw [evalPathStack_postorderRelaxedTree hk P, map_finRange_eq_ofFn,
        isValidBEmitted_zip_ofFn_iff]

/-- Bijection (`2 ≤ k`) between `PostorderMinimalDFATree k n` and automatic $B$-paths ending at
`((k - 1) * n, n)`. -/
noncomputable def postorderMinimalDFATreeEquivAutomaticBPathAt {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    PostorderMinimalDFATree k n ≃ AutomaticBPathAt k ((k - 1) * n) n :=
  (postorderMinimalDFATreeEquivHorizColored hk n).trans
    (automaticBPathAtEquivHorizColored hk ((k - 1) * n) n).symm

/-- Canonical bijection (`2 ≤ k`) between isomorphism classes of `(n + 1)`-state minimal finite
DFAs recognizing finite languages over `Fin k` and automatic $B$-paths ending at
`((k - 1) * n, n)`. -/
noncomputable def minimalFiniteDFAIsoClassEquivAutomaticBPathAt {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    MinimalFiniteDFAIsoClass k n ≃ AutomaticBPathAt k ((k - 1) * n) n :=
  (minimalFiniteDFAIsoClassEquivPostorderTree hk n).trans
    (postorderMinimalDFATreeEquivAutomaticBPathAt hk n)

/-- **Proposition 11**: for every alphabet size `k ≥ 2` and every
`n : ℕ`, the number of isomorphism classes of `(n + 1)`-state minimal DFAs recognizing a finite
language over `Fin k` equals `dfaPathCount k (((k - 1) * n : ℕ) : ℤ) n` ($b_{(k - 1) n, n}$). -/
theorem card_minimalFiniteDFAIsoClass {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (Fintype.card (MinimalFiniteDFAIsoClass k n) : ℤ) =
      dfaPathCount k (((k - 1) * n : ℕ) : ℤ) n := by
  rw [Fintype.card_congr (minimalFiniteDFAIsoClassEquivAutomaticBPathAt hk n),
    card_automaticBPathAt hk]

/-- Table 3 check (`k = 2, n = 0`): `1` minimal binary DFA with `1` state (`n + 1 = 1`). -/
theorem card_minimalFiniteDFAIsoClass_two_zero :
    Fintype.card (MinimalFiniteDFAIsoClass 2 0) = 1 := by
  apply Nat.cast_injective (R := ℤ)
  rw [card_minimalFiniteDFAIsoClass (by decide) 0]
  simp

/-- Table 3 check (`k = 2, n = 1`): `1` minimal binary DFA with `2` states (`n + 1 = 2`). -/
theorem card_minimalFiniteDFAIsoClass_two_one :
    Fintype.card (MinimalFiniteDFAIsoClass 2 1) = 1 := by
  apply Nat.cast_injective (R := ℤ)
  rw [card_minimalFiniteDFAIsoClass (by decide) 1]
  simpa using Option.some.inj (congrArg (fun l : List ℤ ↦ l[1]?) dfaPathCount_table_k2)

/-- Table 3 check (`k = 2, n = 2`): `6` minimal binary DFAs with `3` states (`n + 1 = 3`),
matching `singleLetterMinimalFiniteDFA`. -/
theorem card_minimalFiniteDFAIsoClass_two_two :
    Fintype.card (MinimalFiniteDFAIsoClass 2 2) = 6 := by
  apply Nat.cast_injective (R := ℤ)
  rw [card_minimalFiniteDFAIsoClass (by decide) 2]
  simpa using Option.some.inj (congrArg (fun l : List ℤ ↦ l[2]?) dfaPathCount_table_k2)

/-- Table 3 check (`k = 2, n = 3`): `60` minimal binary DFAs with `4` states (`n + 1 = 4`). -/
theorem card_minimalFiniteDFAIsoClass_two_three :
    Fintype.card (MinimalFiniteDFAIsoClass 2 3) = 60 := by
  apply Nat.cast_injective (R := ℤ)
  rw [card_minimalFiniteDFAIsoClass (by decide) 3]
  simpa using Option.some.inj (congrArg (fun l : List ℤ ↦ l[3]?) dfaPathCount_table_k2)

/-- Table 3 check (`k = 3, n = 2`): `14` minimal ternary DFAs with `3` states (`n + 1 = 3`). -/
theorem card_minimalFiniteDFAIsoClass_three_two :
    Fintype.card (MinimalFiniteDFAIsoClass 3 2) = 14 := by
  apply Nat.cast_injective (R := ℤ)
  rw [card_minimalFiniteDFAIsoClass (by decide) 2]
  simpa using Option.some.inj (congrArg (fun l : List ℤ ↦ l[2]?) dfaPathCount_table_k3)

end Papers.arxiv_2404_08415
