module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Remoteness of graphs with given size and connectivity constraints",
   arXiv:2405.15058, https://arxiv.org/abs/2405.15058, DOI:
   https://doi.org/10.1016/j.disc.2025.114451. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15058.LambdaPathCompleteDefs

/-!
# `λ`-Edge-Connected Path-Complete Graphs: Parametric Chain, Size Bounds, and `PK^λ_{n, m}`

Formalizes Lemma 4.2(b)–(c), exact maximum-remoteness bounds
and attainment witnesses across `λ`-edge-connected path-complete graphs of order `n` (supporting
Corollary 4.4), and the extremal graph
`PK^λ_{n, m}` for `λ ∈ {2, 3}` from Section 4 of Dankelmann, Mafunda, and Mallu
(`arXiv:2405.15058v1`).

## Main declarations

- **Lemma 4.2(b)**: `IsLambdaPathComplete.card_edgeFinset_lt_and_remoteness_ge_or_symm`,
  `IsLambdaPathComplete.iso_of_card_edgeFinset_eq`.
- **Lemma 4.2(c)**: `eps2`, `eps2_def`, `eps3`, `eps3_def`,
  `IsLambdaPathComplete.card_edgeFinset_bounds_two`,
  `IsLambdaPathComplete.card_edgeFinset_bounds_three`,
  `exists_isLambdaPathComplete_min_size_two`, `exists_isLambdaPathComplete_min_size_three`,
  `exists_isLambdaPathComplete_max_size`, `exists_isLambdaPathComplete_size_gap`.
- **Maximum remoteness of `λ`-edge-connected path-complete graphs**:
  `IsLambdaPathComplete.remoteness_le_of_two`, `IsLambdaPathComplete.remoteness_le_of_three`,
  `exists_isLambdaPathComplete_max_remoteness_two`,
  `exists_isLambdaPathComplete_max_remoteness_three`.
- **Extremal graph `PK^λ_{n, m}`**: `pkLambda`, `instDecidableRelPkLambdaAdj`, `pkLambda_spec`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.15058v1`):
- `\label{la:3pc-size-vs-remoteness}`(b)–(c) (lines 516–608):
  `IsLambdaPathComplete.card_edgeFinset_lt_and_remoteness_ge_or_symm`,
  `IsLambdaPathComplete.iso_of_card_edgeFinset_eq`, `eps2`, `eps3`,
  `IsLambdaPathComplete.card_edgeFinset_bounds_two`,
  `IsLambdaPathComplete.card_edgeFinset_bounds_three`,
  `exists_isLambdaPathComplete_min_size_two`, `exists_isLambdaPathComplete_min_size_three`,
  `exists_isLambdaPathComplete_max_size`, `exists_isLambdaPathComplete_size_gap`.
- `\label{coro:bound-in-terms-of-order-and-lambda}` path-complete evaluation (lines 753–776):
  `IsLambdaPathComplete.remoteness_le_of_two`, `IsLambdaPathComplete.remoteness_le_of_three`,
  `exists_isLambdaPathComplete_max_remoteness_two`,
  `exists_isLambdaPathComplete_max_remoteness_three`.
- Definition of `PK^λ_{n, m}` (lines 614–620): `pkLambda`, `instDecidableRelPkLambdaAdj`,
  `pkLambda_spec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_15058

open SimpleGraph

/-! ### 1. Parametric Chain on `A_n^λ` and Lemma 4.2(b) -/

private lemma le_add_one_mul_sq (lam k : ℕ) : k ≤ (lam + 1) * k ^ 2 := by
  have hk : k ≤ k ^ 2 := by rw [sq]; cases k with | zero => simp | succ m => nlinarith
  exact hk.trans (Nat.le_mul_of_pos_left _ (by omega))

private inductive Param (lam n : ℕ)
  | g1 (k a b : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : lam ≤ a * b)
      (hn : (lam + 1) * k + a + b = n)
  | g2 (k a b : ℕ) (ha : lam ≤ a) (hb : 1 ≤ b) (hn : (lam + 1) * k + 1 + a + b = n)
  | g3 (k a : ℕ) (hlam3 : lam = 3) (hk : 1 ≤ k) (ha : 3 ≤ a) (hn : 4 * k + 3 + a = n)

private def Param.blocks {lam n : ℕ} : Param lam n → List ℕ
  | .g1 k a b _ _ _ _ _ => g1Blocks lam k a b
  | .g2 k a b _ _ _ => g2Blocks lam k a b
  | .g3 k a _ _ _ _ => g3Blocks k a

private def Param.edges {lam n : ℕ} : Param lam n → ℕ
  | .g1 k a b _ _ _ _ _ => k * (lam.choose 2 + 2 * lam) - lam + (a + b).choose 2 + lam * a
  | .g2 k a b _ _ _ => k * (lam.choose 2 + 2 * lam) + (a + b).choose 2 + a
  | .g3 k a _ _ _ _ => 9 * k + 4 + 3 * a + a.choose 2

private def Param.tr {lam n : ℕ} : Param lam n → ℕ
  | .g1 k a b _ _ _ _ _ => (lam + 1) * k ^ 2 - k + 2 * k * (a + b) + b
  | .g2 k a b _ _ _ => (lam + 1) * k ^ 2 + k + (2 * k + 1) * (a + b) + b
  | .g3 k a _ _ _ _ => 4 * k ^ 2 + 5 * k + (2 * k + 1) * a + 2

private def Param.isA {lam n : ℕ} : Param lam n → Prop | .g3 .. => False | _ => True

private def Param.key {lam n : ℕ} : Param lam n → ℕ × ℕ × ℕ
  | .g1 k _ b _ _ _ _ _ => (k, 0, b)
  | .g2 k _ b _ _ _ => (k, 1, b)
  | .g3 k _ _ _ _ _ => (k, 2, 0)

private lemma Param.card_verts {lam n : ℕ} (p : Param lam n) :
    Fintype.card (Σ i : Fin p.blocks.length, Fin p.blocks[i]) = n := by
  cases p with
  | g1 _ _ _ _ _ _ _ hn => exact (card_g1Blocks_verts _ _ _ _).trans hn
  | g2 _ _ _ _ _ hn => exact (card_g2Blocks_verts _ _ _ _).trans hn
  | g3 _ _ _ _ _ hn => exact (card_g3Blocks_verts _ _).trans hn

private lemma Param.card_edgeFinset {lam n : ℕ} (p : Param lam n)
    [inst : DecidableRel (cliqueListSeqSum p.blocks).Adj] :
    (cliqueListSeqSum p.blocks).edgeFinset.card = p.edges := by
  cases p with
  | g1 k a b hk _ _ _ _ => exact @card_edgeFinset_g1Blocks lam k a b hk inst
  | g2 k a b _ _ _ => exact @card_edgeFinset_g2Blocks lam k a b inst
  | g3 k a _ hk _ _ => exact @card_edgeFinset_g3Blocks k a hk inst

private lemma Param.maxTransmission {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (p : Param lam n) : (cliqueListSeqSum p.blocks).maxTransmission = p.tr := by
  cases p with
  | g1 _ _ _ hk ha hb hab _ => exact maxTransmission_g1Blocks hlam hk ha hb hab
  | g2 _ _ _ ha hb _ => exact maxTransmission_g2Blocks hlam ha hb
  | g3 _ _ _ hk ha _ => exact maxTransmission_g3Blocks hk ha

private lemma Param.isLambdaPathComplete {lam n : ℕ} (p : Param lam n) :
    IsLambdaPathComplete lam (cliqueListSeqSum p.blocks) := by
  rw [isLambdaPathComplete_def]
  cases p with
  | g1 k a b hk ha hb hab _ => exact Or.inl ⟨k, a, b, hk, ha, hb, hab, ⟨Iso.refl⟩⟩
  | g2 k a b ha hb _ => exact Or.inr (Or.inl ⟨k, a, b, ha, hb, ⟨Iso.refl⟩⟩)
  | g3 k a hlam3 hk ha _ => exact Or.inr (Or.inr ⟨hlam3, k, a, hk, ha, ⟨Iso.refl⟩⟩)

private lemma exists_param_of_isLambdaPathComplete {lam n : ℕ} {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hcard : Fintype.card V = n) (hH : IsLambdaPathComplete lam H) :
    ∃ p : Param lam n, Nonempty (H ≃g cliqueListSeqSum p.blocks) := by
  rw [isLambdaPathComplete_def] at hH
  rcases hH with ⟨k, a, b, hk, ha, hb, hab, ⟨e⟩⟩ | ⟨k, a, b, ha, hb, ⟨e⟩⟩ |
      ⟨hlam3, k, a, hk, ha, ⟨e⟩⟩
  · exact ⟨.g1 k a b hk ha hb hab (by rw [← hcard, Fintype.card_congr e.toEquiv,
      card_g1Blocks_verts]), ⟨e⟩⟩
  · exact ⟨.g2 k a b ha hb (by rw [← hcard, Fintype.card_congr e.toEquiv,
      card_g2Blocks_verts]), ⟨e⟩⟩
  · exact ⟨.g3 k a hlam3 hk ha (by rw [← hcard, Fintype.card_congr e.toEquiv,
      card_g3Blocks_verts]), ⟨e⟩⟩

private def Param.stepA {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ)) :
    (p : Param lam n) → p.isA → p.key ≠ (0, 1, 1) → Param lam n
  | .g1 k a b hk ha hb hab hn, _, _ =>
    if hb1 : 2 ≤ b then
      .g1 k (a + 1) (b - 1) hk (by omega) (by omega)
        (by
          obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb1
          rw [show 2 + b' - 1 = b' + 1 by omega]
          rcases eq_or_lt_of_le ha with rfl | _ <;> rcases hlam with rfl | rfl <;> nlinarith)
        (by omega)
    else .g2 (k - 1) lam (a + 1) le_rfl (by omega)
      (by cases k with | zero => omega | succ k' => rw [Nat.mul_succ] at hn; dsimp; omega)
  | .g2 k a b ha hb hn, _, hne =>
    if hb1 : 2 ≤ b then .g2 k (a + 1) (b - 1) (by omega) (by omega) (by omega)
    else .g1 k 1 (a + 1) (by
      by_contra hk0; apply hne; simp [Param.key, show k = 0 by omega, show b = 1 by omega])
      le_rfl (by omega) (by omega) (by omega)

private lemma Param.stepA_isA {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (p : Param lam n) (hA : p.isA) (hne : p.key ≠ (0, 1, 1)) :
    (p.stepA hlam hA hne).isA := by
  cases p with | g1 | g2 => dsimp [Param.stepA]; split_ifs <;> trivial | g3 => cases hA

private lemma Param.stepA_spec {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (p : Param lam n) (hA : p.isA) (hne : p.key ≠ (0, 1, 1)) :
    (p.stepA hlam hA hne).tr + 1 = p.tr ∧
      p.edges + 1 ≤ (p.stepA hlam hA hne).edges ∧
      (p.stepA hlam hA hne).edges ≤ p.edges + lam := by
  have hlam1 : 1 ≤ lam := by rcases hlam with rfl | rfl <;> omega
  cases p with
  | g1 k a b hk ha hb hab hn =>
    dsimp only [Param.stepA]; split_ifs with hb1
    · dsimp only [Param.tr, Param.edges]
      rw [show a + 1 + (b - 1) = a + b by omega, Nat.mul_succ lam a]
      refine ⟨by zify [le_add_one_mul_sq lam k, hb]; ring, ?_, ?_⟩ <;> omega
    · dsimp only [Param.tr, Param.edges]
      obtain rfl : b = 1 := by omega
      rw [choose_two_add lam (a + 1)]
      have hle : lam ≤ k * (lam.choose 2 + 2 * lam) :=
        (by omega : lam ≤ lam.choose 2 + 2 * lam).trans (Nat.le_mul_of_pos_left _ (by omega))
      have heq : (k - 1) * (lam.choose 2 + 2 * lam) +
          (lam.choose 2 + (a + 1).choose 2 + lam * (a + 1)) + lam =
          k * (lam.choose 2 + 2 * lam) - lam + (a + 1).choose 2 + lam * a + lam := by
        zify [hk, hle]; ring
      exact ⟨by zify [le_add_one_mul_sq lam k, hk]; ring, by omega, by omega⟩
  | g2 k a b ha hb hn =>
    dsimp only [Param.stepA]; split_ifs with hb1
    · dsimp only [Param.tr, Param.edges]
      rw [show a + 1 + (b - 1) = a + b by omega]
      exact ⟨by zify [hb]; ring, by omega, by omega⟩
    · dsimp only [Param.tr, Param.edges]
      obtain rfl : b = 1 := by omega
      have hk1 : 1 ≤ k := by by_contra h; apply hne; simp [Param.key, show k = 0 by omega]
      rw [choose_two_add 1 (a + 1), show (1 : ℕ).choose 2 = 0 by decide]
      have hle : lam ≤ k * (lam.choose 2 + 2 * lam) :=
        (by omega : lam ≤ lam.choose 2 + 2 * lam).trans (Nat.le_mul_of_pos_left _ (by omega))
      have heq : k * (lam.choose 2 + 2 * lam) - lam + (0 + (a + 1).choose 2 + 1 * (a + 1)) +
          lam * 1 = k * (lam.choose 2 + 2 * lam) + (a + 1).choose 2 + a + 1 := by
        zify [hle]; ring
      exact ⟨by zify [le_add_one_mul_sq lam k]; ring, by omega, by omega⟩
  | g3 => cases hA

private lemma Param.tr_min {lam n : ℕ} (p : Param lam n) : n ≤ p.tr := by
  cases p with
  | g1 k a b hk ha hb hab hn =>
    dsimp only [Param.tr]; zify [le_add_one_mul_sq lam k]; nlinarith
  | g2 | g3 => dsimp only [Param.tr]; nlinarith

private lemma Param.key_eq_base_iff {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (p : Param lam n) (hA : p.isA) : p.key = (0, 1, 1) ↔ p.tr = n := by
  cases p with
  | g1 k a b hk ha hb hab hn =>
    simp only [Param.key, Prod.mk.injEq, zero_ne_one, false_and, and_false, false_iff, Param.tr]
    intro heq
    have hk2 := le_add_one_mul_sq lam k
    have hnZ : ((lam : ℤ) + 1) * k + a + b = n := by exact_mod_cast hn
    zify [hk2] at heq hk ha hb
    rcases hlam with rfl | rfl <;> nlinarith
  | g2 k a b ha hb hn =>
    simp only [Param.key, Prod.mk.injEq, true_and, Param.tr]
    exact ⟨fun ⟨h1, h2⟩ ↦ by subst h1 h2; omega, fun heq ↦ by
      rcases hlam with rfl | rfl <;> exact ⟨by nlinarith, by nlinarith⟩⟩
  | g3 => cases hA

private def Param.iterStepA {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ)) :
    (p : Param lam n) → p.isA → ℕ → Param lam n
  | p, _, 0 => p
  | p, hA, d + 1 =>
    if hne : p.key = (0, 1, 1) then p
    else Param.iterStepA hlam (p.stepA hlam hA hne) (p.stepA_isA hlam hA hne) d

private lemma Param.iterStepA_spec {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ)) :
    ∀ (d : ℕ) (p : Param lam n) (hA : p.isA), n + d ≤ p.tr →
      (p.iterStepA hlam hA d).isA ∧
      (p.iterStepA hlam hA d).tr + d = p.tr ∧
      p.edges + d ≤ (p.iterStepA hlam hA d).edges ∧
      (p.iterStepA hlam hA d).edges ≤ p.edges + lam * d
  | 0, p, hA, _ => ⟨hA, by simp [Param.iterStepA], by simp [Param.iterStepA],
      by simp [Param.iterStepA]⟩
  | d + 1, p, hA, hd => by
    have hne : p.key ≠ (0, 1, 1) := fun h ↦ by
      have := (p.key_eq_base_iff hlam hA).mp h; omega
    have hst := p.stepA_spec hlam hA hne
    have ih := Param.iterStepA_spec hlam d (p.stepA hlam hA hne) (p.stepA_isA hlam hA hne)
      (by omega)
    simpa only [Param.iterStepA, hne, ↓reduceDIte] using ⟨ih.1, by omega, by omega, by nlinarith⟩

private lemma Param.iterStepA_succ {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ)) :
    ∀ (k : ℕ) (q : Param lam n) (hq : q.isA) (hk : n + k < q.tr),
      q.iterStepA hlam hq (k + 1) =
        (q.iterStepA hlam hq k).stepA hlam (q.iterStepA_spec hlam k hq (by omega)).1
          (fun h ↦ by
            have := ((q.iterStepA hlam hq k).key_eq_base_iff hlam
              (q.iterStepA_spec hlam k hq (by omega)).1).mp h
            have := (q.iterStepA_spec hlam k hq (by omega)).2.1; omega)
  | 0, q, hq, hk => by
    have hne : q.key ≠ (0, 1, 1) := fun h ↦ by have := (q.key_eq_base_iff hlam hq).mp h; omega
    simp [Param.iterStepA, hne]
  | k + 1, q, hq, hk => by
    have hne : q.key ≠ (0, 1, 1) := fun h ↦ by have := (q.key_eq_base_iff hlam hq).mp h; omega
    have hst := q.stepA_spec hlam hq hne
    simp only [Param.iterStepA, hne, ↓reduceDIte]
    exact Param.iterStepA_succ hlam k (q.stepA hlam hq hne) (q.stepA_isA hlam hq hne) (by omega)

private lemma Param.tr_lt_of_lex {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    {p q : Param lam n} (hp : p.isA) (hq : q.isA)
    (hlex : p.key.1 < q.key.1 ∨ (p.key.1 = q.key.1 ∧ p.key.2.1 < q.key.2.1) ∨
      (p.key.1 = q.key.1 ∧ p.key.2.1 = q.key.2.1 ∧ p.key.2.2 < q.key.2.2)) :
    p.tr < q.tr := by
  have hlam2 : 2 ≤ lam := by rcases hlam with rfl | rfl <;> omega
  cases p with
  | g3 => cases hp
  | g1 k1 a1 b1 hk1 ha1 hb1 hab1 hn1 =>
    cases q with
    | g3 => cases hq
    | g1 k2 a2 b2 hk2 ha2 hb2 hab2 hn2 =>
      dsimp only [Param.key, Param.tr] at hlex ⊢
      rcases hlex with hlt | ⟨_, hlt⟩ | ⟨rfl, _, hlt⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        have hab2' : 3 ≤ a2 + b2 := by rcases eq_or_lt_of_le ha2 with rfl | _ <;> omega
        have hn1Z : ((lam : ℤ) + 1) * k1 + a1 + b1 = n := by exact_mod_cast hn1
        have hn2Z : ((lam : ℤ) + 1) * (k1 + d + 1) + a2 + b2 = n := by exact_mod_cast hn2
        have hsum : (a1 : ℤ) + b1 = ((lam : ℤ) + 1) * (d + 1) + a2 + b2 := by linarith
        zify [le_add_one_mul_sq lam k1, le_add_one_mul_sq lam (k1 + d + 1)] at hab2' hlam2 ⊢
        nlinarith [sq_nonneg (d : ℤ)]
      · omega
      · rw [show a1 + b1 = a2 + b2 by omega]; omega
    | g2 k2 a2 b2 ha2 hb2 hn2 =>
      dsimp only [Param.key, Param.tr] at hlex ⊢
      rcases hlex with hlt | ⟨rfl, _⟩ | ⟨_, hlt, _⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        have hn1Z : ((lam : ℤ) + 1) * k1 + a1 + b1 = n := by exact_mod_cast hn1
        have hn2Z : ((lam : ℤ) + 1) * (k1 + d + 1) + 1 + a2 + b2 = n := by exact_mod_cast hn2
        have hsum : (a1 : ℤ) + b1 = ((lam : ℤ) + 1) * (d + 1) + 1 + a2 + b2 := by linarith
        zify [le_add_one_mul_sq lam k1] at ha2 hb2 hlam2 ⊢
        nlinarith [sq_nonneg (d : ℤ)]
      · have hn1Z : ((lam : ℤ) + 1) * k1 + a1 + b1 = n := by exact_mod_cast hn1
        have hn2Z : ((lam : ℤ) + 1) * k1 + 1 + a2 + b2 = n := by exact_mod_cast hn2
        have hsum : (a1 : ℤ) + b1 = 1 + a2 + b2 := by linarith
        zify [le_add_one_mul_sq lam k1] at hk1 ha2 hb2 hlam2 ⊢; nlinarith
      · omega
  | g2 k1 a1 b1 ha1 hb1 hn1 =>
    cases q with
    | g3 => cases hq
    | g1 k2 a2 b2 hk2 ha2 hb2 hab2 hn2 =>
      dsimp only [Param.key, Param.tr] at hlex ⊢
      rcases hlex with hlt | ⟨_, hlt⟩ | ⟨_, hlt, _⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        have hab2' : 3 ≤ a2 + b2 := by rcases eq_or_lt_of_le ha2 with rfl | _ <;> omega
        have hn1Z : ((lam : ℤ) + 1) * k1 + 1 + a1 + b1 = n := by exact_mod_cast hn1
        have hn2Z : ((lam : ℤ) + 1) * (k1 + d + 1) + a2 + b2 = n := by exact_mod_cast hn2
        have hsum : (a1 : ℤ) + b1 + 1 = ((lam : ℤ) + 1) * (d + 1) + a2 + b2 := by linarith
        zify [le_add_one_mul_sq lam (k1 + d + 1)] at hab2' hlam2 ⊢
        nlinarith [sq_nonneg (d : ℤ)]
      · omega
      · omega
    | g2 k2 a2 b2 ha2 hb2 hn2 =>
      dsimp only [Param.key, Param.tr] at hlex ⊢
      rcases hlex with hlt | ⟨_, hlt⟩ | ⟨rfl, _, hlt⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        have hn1Z : ((lam : ℤ) + 1) * k1 + 1 + a1 + b1 = n := by exact_mod_cast hn1
        have hn2Z : ((lam : ℤ) + 1) * (k1 + d + 1) + 1 + a2 + b2 = n := by exact_mod_cast hn2
        have hsum : (a1 : ℤ) + b1 = ((lam : ℤ) + 1) * (d + 1) + a2 + b2 := by linarith
        zify at ha2 hb2 hlam2 ⊢; nlinarith [sq_nonneg (d : ℤ)]
      · omega
      · rw [show a1 + b1 = a2 + b2 by omega]; omega

private lemma Param.eq_of_key_eq_A {lam n : ℕ} {p q : Param lam n}
    (hp : p.isA) (hq : q.isA) (hkey : p.key = q.key) :
    p.blocks = q.blocks ∧ p.edges = q.edges ∧ p.tr = q.tr := by
  cases p with
  | g3 => cases hp
  | g1 k1 a1 b1 _ _ _ _ hn1 =>
    cases q with
    | g3 => cases hq
    | g2 => simp only [Param.key, Prod.mk.injEq] at hkey; omega
    | g1 k2 a2 b2 _ _ _ _ hn2 =>
      simp only [Param.key, Prod.mk.injEq] at hkey
      obtain ⟨rfl, _, rfl⟩ := hkey
      have ha_eq : a1 = a2 := by omega
      subst ha_eq; exact ⟨rfl, rfl, rfl⟩
  | g2 k1 a1 b1 _ _ hn1 =>
    cases q with
    | g3 => cases hq
    | g1 => simp only [Param.key, Prod.mk.injEq] at hkey; omega
    | g2 k2 a2 b2 _ _ hn2 =>
      simp only [Param.key, Prod.mk.injEq] at hkey
      obtain ⟨rfl, _, rfl⟩ := hkey
      have ha_eq : a1 = a2 := by omega
      subst ha_eq; exact ⟨rfl, rfl, rfl⟩

private lemma Param.eq_of_tr_eq_A {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    {p q : Param lam n} (hp : p.isA) (hq : q.isA) (htr : p.tr = q.tr) :
    p.blocks = q.blocks ∧ p.edges = q.edges := by
  have hkey : p.key = q.key := by
    by_contra hne
    rcases lt_trichotomy p.key.1 q.key.1 with h | h1 | h
    · exact ne_of_lt (Param.tr_lt_of_lex hlam hp hq (Or.inl h)) htr
    · rcases lt_trichotomy p.key.2.1 q.key.2.1 with h | h2 | h
      · exact ne_of_lt (Param.tr_lt_of_lex hlam hp hq (Or.inr (Or.inl ⟨h1, h⟩))) htr
      · rcases lt_trichotomy p.key.2.2 q.key.2.2 with h | h3 | h
        · exact ne_of_lt (Param.tr_lt_of_lex hlam hp hq (Or.inr (Or.inr ⟨h1, h2, h⟩))) htr
        · exact hne (Prod.ext h1 (Prod.ext h2 h3))
        · exact ne_of_lt (Param.tr_lt_of_lex hlam hq hp
            (Or.inr (Or.inr ⟨h1.symm, h2.symm, h⟩))) htr.symm
      · exact ne_of_lt (Param.tr_lt_of_lex hlam hq hp (Or.inr (Or.inl ⟨h1.symm, h⟩))) htr.symm
    · exact ne_of_lt (Param.tr_lt_of_lex hlam hq hp (Or.inl h)) htr.symm
  have h := Param.eq_of_key_eq_A hp hq hkey; exact ⟨h.1, h.2.1⟩

private lemma Param.edges_lt_of_tr_gt_A {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    {p q : Param lam n} (hp : p.isA) (hq : q.isA) (hgt : q.tr < p.tr) :
    p.edges < q.edges := by
  have hmin := q.tr_min
  have hspec := p.iterStepA_spec hlam (p.tr - q.tr) hp (by omega)
  have heq := (Param.eq_of_tr_eq_A hlam hspec.1 hq (by omega)).2; omega

private def g3LowerParam {n : ℕ} (k a : ℕ) (hk : 1 ≤ k) (ha : 3 ≤ a)
    (hn : 4 * k + 3 + a = n) : Param 3 n :=
  .g1 k 1 (a + 2) hk le_rfl (by omega) (by omega) (by omega)

private def g3UpperParam {n : ℕ} (k a : ℕ) (hk : 1 ≤ k) (ha : 3 ≤ a)
    (hn : 4 * k + 3 + a = n) : Param 3 n :=
  .g1 k 2 (a + 1) hk (by omega) (by omega) (by omega) (by omega)

private lemma g3_bracket {n k a : ℕ} (hk : 1 ≤ k) (ha : 3 ≤ a) (hn : 4 * k + 3 + a = n) :
    (Param.g3 (lam := 3) (n := n) k a rfl hk ha hn).tr = (g3LowerParam k a hk ha hn).tr ∧
    (g3UpperParam k a hk ha hn).tr + 1 = (Param.g3 (lam := 3) (n := n) k a rfl hk ha hn).tr ∧
    (Param.g3 (lam := 3) (n := n) k a rfl hk ha hn).edges =
      (g3LowerParam k a hk ha hn).edges + 1 ∧
    (g3UpperParam k a hk ha hn).edges =
      (Param.g3 (lam := 3) (n := n) k a rfl hk ha hn).edges + 2 := by
  have hch : (a + 3).choose 2 = a.choose 2 + 3 + 3 * a := by
    rw [choose_two_add a 3, show (3 : ℕ).choose 2 = 3 by decide]; ring
  have hk2 : k ≤ 4 * k ^ 2 := le_add_one_mul_sq 3 k
  have h9k : 3 ≤ k * (3 + 2 * 3) := by omega
  refine ⟨by dsimp [g3LowerParam, Param.tr]; zify [hk2]; ring,
    by dsimp [g3UpperParam, Param.tr]; zify [hk2]; ring, ?_, ?_⟩
  · dsimp only [g3LowerParam, Param.edges]
    rw [show 1 + (a + 2) = a + 3 by omega, hch, show (3 : ℕ).choose 2 = 3 by decide]
    zify [h9k]; ring
  · dsimp only [g3UpperParam, Param.edges]
    rw [show 2 + (a + 1) = a + 3 by omega, hch, show (3 : ℕ).choose 2 = 3 by decide]
    zify [h9k]; ring

private lemma Param.compare_all {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (p q : Param lam n) :
    (p.blocks = q.blocks ∧ p.edges = q.edges) ∨
      (p.edges < q.edges ∧ q.tr ≤ p.tr) ∨
      (q.edges < p.edges ∧ p.tr ≤ q.tr) := by
  have hcompA : ∀ (u v : Param lam n), u.isA → v.isA →
      (u.blocks = v.blocks ∧ u.edges = v.edges) ∨ (u.edges < v.edges ∧ v.tr ≤ u.tr) ∨
      (v.edges < u.edges ∧ u.tr ≤ v.tr) := fun u v hu hv ↦ by
    rcases lt_trichotomy u.tr v.tr with hlt | heq | hgt
    · exact Or.inr (Or.inr ⟨Param.edges_lt_of_tr_gt_A hlam hv hu hlt, hlt.le⟩)
    · exact Or.inl (Param.eq_of_tr_eq_A hlam hu hv heq)
    · exact Or.inr (Or.inl ⟨Param.edges_lt_of_tr_gt_A hlam hu hv hgt, hgt.le⟩)
  have hg3_vs_A : ∀ (k a : ℕ) (hlam3 : lam = 3) (hk : 1 ≤ k) (ha : 3 ≤ a)
      (hn : 4 * k + 3 + a = n) (v : Param lam n), v.isA →
      let g := Param.g3 (lam := lam) (n := n) k a hlam3 hk ha hn
      (g.edges < v.edges ∧ v.tr ≤ g.tr) ∨ (v.edges < g.edges ∧ g.tr ≤ v.tr) := by
    intro k a hlam3 hk ha hn v hv; subst hlam3
    have ⟨htr1, htr2, he1, he2⟩ := g3_bracket hk ha hn
    rcases le_or_gt (g3LowerParam k a hk ha hn).tr v.tr with hge | hlt
    · rcases eq_or_lt_of_le hge with heq | hgt
      · have := (Param.eq_of_tr_eq_A hlam (p := g3LowerParam k a hk ha hn) (q := v)
          trivial hv heq).2
        exact Or.inr ⟨by omega, by omega⟩
      · have := Param.edges_lt_of_tr_gt_A hlam (p := v) (q := g3LowerParam k a hk ha hn)
          hv trivial hgt
        exact Or.inr ⟨by omega, by omega⟩
    · rcases eq_or_lt_of_le (show v.tr ≤ (g3UpperParam k a hk ha hn).tr by omega) with heq | hlt2
      · have := (Param.eq_of_tr_eq_A hlam (p := v) (q := g3UpperParam k a hk ha hn)
          hv trivial heq).2
        exact Or.inl ⟨by omega, by omega⟩
      · have := Param.edges_lt_of_tr_gt_A hlam (p := g3UpperParam k a hk ha hn) (q := v)
          trivial hv hlt2
        exact Or.inl ⟨by omega, by omega⟩
  by_cases hp : p.isA <;> by_cases hq : q.isA
  · exact hcompA p q hp hq
  · cases q with
    | g1 | g2 => exact absurd trivial hq
    | g3 k2 a2 hlam3 hk2 ha2 hn2 =>
      rcases hg3_vs_A k2 a2 hlam3 hk2 ha2 hn2 p hp with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  · cases p with
    | g1 | g2 => exact absurd trivial hp
    | g3 k1 a1 hlam3 hk1 ha1 hn1 => exact Or.inr (hg3_vs_A k1 a1 hlam3 hk1 ha1 hn1 q hq)
  · cases p with
    | g1 | g2 => exact absurd trivial hp
    | g3 k1 a1 hlam3 hk1 ha1 hn1 =>
      cases q with
      | g1 | g2 => exact absurd trivial hq
      | g3 k2 a2 _ hk2 ha2 hn2 =>
        have hstep : ∀ {k₁ a₁ k₂ a₂ : ℕ}, k₁ < k₂ → 3 ≤ a₂ →
            4 * k₁ + 3 + a₁ = 4 * k₂ + 3 + a₂ →
            9 * k₂ + 4 + 3 * a₂ + a₂.choose 2 < 9 * k₁ + 4 + 3 * a₁ + a₁.choose 2 ∧
            4 * k₁ ^ 2 + 5 * k₁ + (2 * k₁ + 1) * a₁ + 2 ≤
              4 * k₂ ^ 2 + 5 * k₂ + (2 * k₂ + 1) * a₂ + 2 := by
          intro k₁ a₁ k₂ a₂ hlt ha₂ heq
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
          obtain rfl : a₁ = a₂ + 4 * (d + 1) := by omega
          rw [choose_two_add a₂ (4 * (d + 1))]
          exact ⟨by nlinarith, by nlinarith⟩
        rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
        · exact Or.inr (Or.inr (hstep hlt ha2 (by omega)))
        · obtain rfl : a1 = a2 := by omega
          exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl (hstep hgt ha1 (by omega)))

/-- Lemma 4.2(b): any two non-isomorphic `lam`-edge-connected path-complete graphs (`lam ∈ {2, 3}`)
of the same order `n` have strictly different edge counts, with the sparser graph having remoteness
greater than or equal to the denser graph. -/
theorem IsLambdaPathComplete.card_edgeFinset_lt_and_remoteness_ge_or_symm {lam n : ℕ}
    {V W : Type*} [Fintype V] [Fintype W] {H : SimpleGraph V} {H' : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel H'.Adj] (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hH : IsLambdaPathComplete lam H) (hH' : IsLambdaPathComplete lam H')
    (hneq : ¬ Nonempty (H ≃g H')) :
    (H.edgeFinset.card < H'.edgeFinset.card ∧ H'.remoteness ≤ H.remoteness) ∨
      (H'.edgeFinset.card < H.edgeFinset.card ∧ H.remoteness ≤ H'.remoteness) := by
  obtain ⟨p, ⟨ep⟩⟩ := exists_param_of_isLambdaPathComplete hV hH
  obtain ⟨q, ⟨eq_⟩⟩ := exists_param_of_isLambdaPathComplete hW hH'
  have hne_bl : p.blocks ≠ q.blocks := fun hbl ↦ hneq ⟨ep.trans ((by rw [hbl] :
      cliqueListSeqSum p.blocks ≃g cliqueListSeqSum q.blocks).trans eq_.symm)⟩
  have hmH : H.edgeFinset.card = p.edges := by
    classical exact ep.card_edgeFinset_eq.trans p.card_edgeFinset
  have hmH' : H'.edgeFinset.card = q.edges := by
    classical exact eq_.card_edgeFinset_eq.trans q.card_edgeFinset
  have hn2 : 2 ≤ n := by have := hH.order_ge hlam; rcases hlam with rfl | rfl <;> omega
  have hrH : H.remoteness = (p.tr : ℝ) / ((n : ℝ) - 1) := by
    rw [ep.remoteness_eq, remoteness_def, p.card_verts, p.maxTransmission hlam]
  have hrH' : H'.remoteness = (q.tr : ℝ) / ((n : ℝ) - 1) := by
    rw [eq_.remoteness_eq, remoteness_def, q.card_verts, q.maxTransmission hlam]
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  rcases Param.compare_all hlam p q with ⟨hbl, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd hbl hne_bl
  · left; rw [hmH, hmH', hrH, hrH']
    exact ⟨h1, div_le_div_of_nonneg_right (by exact_mod_cast h2) hden.le⟩
  · right; rw [hmH, hmH', hrH, hrH']
    exact ⟨h1, div_le_div_of_nonneg_right (by exact_mod_cast h2) hden.le⟩

/-- Two `lam`-edge-connected path-complete graphs (`lam ∈ {2, 3}`) of the same order and edge count
are graph-isomorphic. -/
theorem IsLambdaPathComplete.iso_of_card_edgeFinset_eq {lam n : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] {H : SimpleGraph V} {H' : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel H'.Adj] (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hH : IsLambdaPathComplete lam H) (hH' : IsLambdaPathComplete lam H')
    (heq : H.edgeFinset.card = H'.edgeFinset.card) : Nonempty (H ≃g H') := by
  by_contra hne
  rcases hH.card_edgeFinset_lt_and_remoteness_ge_or_symm hlam hV hW hH' hne with
    ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> omega

/-! ### 2. Lemma 4.2(c) and Maximum Remoteness of `λ`-Edge-Connected Path-Complete Graphs -/

/-- Additive remainder `ε_2(n)` in Lemma 4.2(c) for `2`-edge-connected path-complete graphs. -/
noncomputable def eps2 (n : ℕ) : ℝ :=
  if n % 3 = 0 then 2 else if n % 3 = 1 then 5 / 3 else 1 / 3

/-- Definitional unfolding of `eps2`. -/
theorem eps2_def (n : ℕ) :
    eps2 n = if n % 3 = 0 then 2 else if n % 3 = 1 then 5 / 3 else 1 / 3 := by rfl

/-- Additive remainder `ε_3(n)` in Lemma 4.2(c) for `3`-edge-connected path-complete graphs. -/
noncomputable def eps3 (n : ℕ) : ℝ :=
  if n % 4 = 0 then 3
  else if n % 4 = 1 then 9 / 4
  else if n % 4 = 2 then 1 / 2
  else -(9 / 4)

/-- Definitional unfolding of `eps3`. -/
theorem eps3_def (n : ℕ) :
    eps3 n = if n % 4 = 0 then 3
      else if n % 4 = 1 then 9 / 4
      else if n % 4 = 2 then 1 / 2
      else -(9 / 4) := by rfl

private def maxParam (lam n : ℕ) (hn : lam + 2 ≤ n) : Param lam n :=
  .g2 0 (n - 2) 1 (by omega) le_rfl (by omega)

private lemma maxParam_isA (lam n : ℕ) (hn : lam + 2 ≤ n) : (maxParam lam n hn).isA := trivial

private lemma maxParam_edges (lam n : ℕ) (hlam : lam ∈ ({2, 3} : Set ℕ)) (hn : lam + 2 ≤ n) :
    (maxParam lam n hn).edges = n.choose 2 - 1 := by
  dsimp only [maxParam, Param.edges]
  have hn2 : 2 ≤ n := by rcases hlam with rfl | rfl <;> omega
  have hch : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
    have := choose_two_add (n - 1) 1
    rw [show n - 1 + 1 = n by omega, show (1 : ℕ).choose 2 = 0 by decide] at this; omega
  rw [show n - 2 + 1 = n - 1 by omega, hch]; omega

private def minParam2 (n : ℕ) (hn : 4 ≤ n) : Param 2 n :=
  if h0 : n % 3 = 0 then
    .g1 ((n - 3) / 3) 1 2 (by omega) le_rfl (by omega) (by omega) (by omega)
  else if h1 : n % 3 = 1 then .g2 ((n - 4) / 3) 2 1 (by omega) le_rfl (by omega)
  else .g2 ((n - 5) / 3) 2 2 (by omega) (by omega) (by omega)

private def minParam3 (n : ℕ) (hn : 5 ≤ n) : Param 3 n :=
  if h0 : n % 4 = 0 then
    .g1 ((n - 4) / 4) 1 3 (by omega) le_rfl (by omega) (by omega) (by omega)
  else if h1 : n % 4 = 1 then .g2 ((n - 5) / 4) 3 1 (by omega) le_rfl (by omega)
  else if h2 : n % 4 = 2 then .g2 ((n - 6) / 4) 3 2 (by omega) (by omega) (by omega)
  else .g2 ((n - 7) / 4) 3 3 (by omega) (by omega) (by omega)

private lemma minParam2_isA (n : ℕ) (hn : 4 ≤ n) : (minParam2 n hn).isA := by
  unfold minParam2; split_ifs <;> trivial

private lemma minParam3_isA (n : ℕ) (hn : 5 ≤ n) : (minParam3 n hn).isA := by
  unfold minParam3; split_ifs <;> trivial

private lemma minParam2_edges_real (n : ℕ) (hn : 4 ≤ n) :
    ((minParam2 n hn).edges : ℝ) = (5 : ℝ) / 3 * (n : ℝ) - eps2 n := by
  unfold minParam2 eps2; split_ifs with h0 h1 <;> dsimp only [Param.edges]
  · rw [show (2 : ℕ).choose 2 = 1 by decide, show (1 + 2 : ℕ).choose 2 = 3 by decide,
      show ((n - 3) / 3) * (1 + 2 * 2) - 2 + 3 + 2 * 1 = 5 * ((n - 3) / 3) + 3 by omega]
    have hq : (3 : ℝ) * (((n - 3) / 3 : ℕ) : ℝ) + 3 = (n : ℝ) := by
      exact_mod_cast (show 3 * ((n - 3) / 3) + 3 = n by omega)
    push_cast; linarith
  · rw [show (2 : ℕ).choose 2 = 1 by decide, show (2 + 1 : ℕ).choose 2 = 3 by decide]
    have hq : (3 : ℝ) * (((n - 4) / 3 : ℕ) : ℝ) + 4 = (n : ℝ) := by
      exact_mod_cast (show 3 * ((n - 4) / 3) + 4 = n by omega)
    push_cast; linarith
  · rw [show (2 : ℕ).choose 2 = 1 by decide, show (2 + 2 : ℕ).choose 2 = 6 by decide]
    have hq : (3 : ℝ) * (((n - 5) / 3 : ℕ) : ℝ) + 5 = (n : ℝ) := by
      exact_mod_cast (show 3 * ((n - 5) / 3) + 5 = n by omega)
    push_cast; linarith

private lemma minParam3_edges_real (n : ℕ) (hn : 5 ≤ n) :
    ((minParam3 n hn).edges : ℝ) = (9 : ℝ) / 4 * (n : ℝ) - eps3 n := by
  unfold minParam3 eps3; split_ifs with h0 h1 h2 <;> dsimp only [Param.edges]
  · rw [show (3 : ℕ).choose 2 = 3 by decide, show (1 + 3 : ℕ).choose 2 = 6 by decide,
      show ((n - 4) / 4) * (3 + 2 * 3) - 3 + 6 + 3 * 1 = 9 * ((n - 4) / 4) + 6 by omega]
    have hq : (4 : ℝ) * (((n - 4) / 4 : ℕ) : ℝ) + 4 = (n : ℝ) := by
      exact_mod_cast (show 4 * ((n - 4) / 4) + 4 = n by omega)
    push_cast; linarith
  · rw [show (3 : ℕ).choose 2 = 3 by decide, show (3 + 1 : ℕ).choose 2 = 6 by decide]
    have hq : (4 : ℝ) * (((n - 5) / 4 : ℕ) : ℝ) + 5 = (n : ℝ) := by
      exact_mod_cast (show 4 * ((n - 5) / 4) + 5 = n by omega)
    push_cast; linarith
  · rw [show (3 : ℕ).choose 2 = 3 by decide, show (3 + 2 : ℕ).choose 2 = 10 by decide]
    have hq : (4 : ℝ) * (((n - 6) / 4 : ℕ) : ℝ) + 6 = (n : ℝ) := by
      exact_mod_cast (show 4 * ((n - 6) / 4) + 6 = n by omega)
    push_cast; linarith
  · rw [show (3 : ℕ).choose 2 = 3 by decide, show (3 + 3 : ℕ).choose 2 = 15 by decide]
    have hq : (4 : ℝ) * (((n - 7) / 4 : ℕ) : ℝ) + 7 = (n : ℝ) := by
      exact_mod_cast (show 4 * ((n - 7) / 4) + 7 = n by omega)
    push_cast; linarith

private lemma minParam2_remoteness_real (n : ℕ) (hn : 4 ≤ n) :
    ((minParam2 n hn).tr : ℝ) / ((n : ℝ) - 1) =
      if n % 3 = 0 ∨ n % 3 = 1 then (n : ℝ) / 3
      else (n : ℝ) / 3 - 2 / (3 * ((n : ℝ) - 1)) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have htr : 3 * ((minParam2 n hn).tr : ℝ) =
      if n % 3 = 0 then (n : ℝ) * ((n : ℝ) - 1)
      else if n % 3 = 1 then (n : ℝ) * ((n : ℝ) - 1)
      else (n : ℝ) * ((n : ℝ) - 1) - 2 := by
    unfold minParam2; split_ifs with h0 h1 <;> dsimp only [Param.tr]
    · set k := (n - 3) / 3
      suffices 3 * (((2 + 1) * k ^ 2 - k + 2 * k * (1 + 2) + 2 : ℕ) : ℤ) =
          (n : ℤ) * ((n : ℤ) - 1) by exact_mod_cast this
      have hk_eq : (3 : ℤ) * k + 3 = n := by exact_mod_cast (show 3 * k + 3 = n by omega)
      zify [le_add_one_mul_sq 2 k]; rw [← hk_eq]; ring
    · set k := (n - 4) / 3
      suffices 3 * (((2 + 1) * k ^ 2 + k + (2 * k + 1) * (2 + 1) + 1 : ℕ) : ℤ) =
          (n : ℤ) * ((n : ℤ) - 1) by exact_mod_cast this
      have hk_eq : (3 : ℤ) * k + 4 = n := by exact_mod_cast (show 3 * k + 4 = n by omega)
      push_cast; rw [← hk_eq]; ring
    · set k := (n - 5) / 3
      suffices 3 * (((2 + 1) * k ^ 2 + k + (2 * k + 1) * (2 + 2) + 2 : ℕ) : ℤ) =
          (n : ℤ) * ((n : ℤ) - 1) - 2 by exact_mod_cast this
      have hk_eq : (3 : ℤ) * k + 5 = n := by exact_mod_cast (show 3 * k + 5 = n by omega)
      push_cast; rw [← hk_eq]; ring
  have htr' : 3 * ((minParam2 n hn).tr : ℝ) =
      if n % 3 = 0 ∨ n % 3 = 1 then (n : ℝ) * ((n : ℝ) - 1)
      else (n : ℝ) * ((n : ℝ) - 1) - 2 := by
    rw [htr]
    by_cases h0 : n % 3 = 0
    · simp [h0]
    · by_cases h1 : n % 3 = 1 <;> simp [h0, h1]
  by_cases h01 : n % 3 = 0 ∨ n % 3 = 1 <;>
    simp only [h01, ↓reduceIte] at htr' ⊢ <;> field_simp <;> linarith

private lemma minParam3_remoteness_real (n : ℕ) (hn : 5 ≤ n) :
    ((minParam3 n hn).tr : ℝ) / ((n : ℝ) - 1) =
      if n % 4 = 0 ∨ n % 4 = 1 then (n : ℝ) / 4
      else if n % 4 = 2 then (n : ℝ) / 4 - 1 / (2 * ((n : ℝ) - 1))
      else (n : ℝ) / 4 - 3 / (2 * ((n : ℝ) - 1)) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have htr : 4 * ((minParam3 n hn).tr : ℝ) =
      if n % 4 = 0 then (n : ℝ) * ((n : ℝ) - 1)
      else if n % 4 = 1 then (n : ℝ) * ((n : ℝ) - 1)
      else if n % 4 = 2 then (n : ℝ) * ((n : ℝ) - 1) - 2
      else (n : ℝ) * ((n : ℝ) - 1) - 6 := by
    unfold minParam3; split_ifs with h0 h1 h2 <;> dsimp only [Param.tr]
    · set k := (n - 4) / 4
      suffices 4 * (((3 + 1) * k ^ 2 - k + 2 * k * (1 + 3) + 3 : ℕ) : ℤ) =
          (n : ℤ) * ((n : ℤ) - 1) by exact_mod_cast this
      have hk_eq : (4 : ℤ) * k + 4 = n := by exact_mod_cast (show 4 * k + 4 = n by omega)
      zify [le_add_one_mul_sq 3 k]; rw [← hk_eq]; ring
    · set k := (n - 5) / 4
      suffices 4 * (((3 + 1) * k ^ 2 + k + (2 * k + 1) * (3 + 1) + 1 : ℕ) : ℤ) =
          (n : ℤ) * ((n : ℤ) - 1) by exact_mod_cast this
      have hk_eq : (4 : ℤ) * k + 5 = n := by exact_mod_cast (show 4 * k + 5 = n by omega)
      push_cast; rw [← hk_eq]; ring
    · set k := (n - 6) / 4
      suffices 4 * (((3 + 1) * k ^ 2 + k + (2 * k + 1) * (3 + 2) + 2 : ℕ) : ℤ) =
          (n : ℤ) * ((n : ℤ) - 1) - 2 by exact_mod_cast this
      have hk_eq : (4 : ℤ) * k + 6 = n := by exact_mod_cast (show 4 * k + 6 = n by omega)
      push_cast; rw [← hk_eq]; ring
    · set k := (n - 7) / 4
      suffices 4 * (((3 + 1) * k ^ 2 + k + (2 * k + 1) * (3 + 3) + 3 : ℕ) : ℤ) =
          (n : ℤ) * ((n : ℤ) - 1) - 6 by exact_mod_cast this
      have hk_eq : (4 : ℤ) * k + 7 = n := by exact_mod_cast (show 4 * k + 7 = n by omega)
      push_cast; rw [← hk_eq]; ring
  have htr' : 4 * ((minParam3 n hn).tr : ℝ) =
      if n % 4 = 0 ∨ n % 4 = 1 then (n : ℝ) * ((n : ℝ) - 1)
      else if n % 4 = 2 then (n : ℝ) * ((n : ℝ) - 1) - 2
      else (n : ℝ) * ((n : ℝ) - 1) - 6 := by
    rw [htr]
    by_cases h0 : n % 4 = 0
    · simp [h0]
    · by_cases h1 : n % 4 = 1 <;> simp [h0, h1]
  by_cases h01 : n % 4 = 0 ∨ n % 4 = 1
  · simp only [h01, ↓reduceIte] at htr' ⊢; field_simp; linarith
  · simp only [h01, ↓reduceIte] at htr' ⊢
    by_cases h2 : n % 4 = 2 <;>
      simp only [h2, ↓reduceIte] at htr' ⊢ <;> field_simp <;> linarith

private lemma Param.le_tr_of_key_le {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    {p q : Param lam n} (hp : p.isA) (hq : q.isA)
    (hkey : p.key.1 < q.key.1 ∨ (p.key.1 = q.key.1 ∧ p.key.2.1 < q.key.2.1) ∨
      (p.key.1 = q.key.1 ∧ p.key.2.1 = q.key.2.1 ∧ p.key.2.2 ≤ q.key.2.2)) :
    p.tr ≤ q.tr := by
  rcases hkey with h | h | ⟨h1, h2, h3⟩
  · exact (Param.tr_lt_of_lex hlam hp hq (Or.inl h)).le
  · exact (Param.tr_lt_of_lex hlam hp hq (Or.inr (Or.inl h))).le
  · rcases eq_or_lt_of_le h3 with h3 | h3
    · exact (Param.eq_of_key_eq_A hp hq (Prod.ext h1 (Prod.ext h2 h3))).2.2.le
    · exact (Param.tr_lt_of_lex hlam hp hq (Or.inr (Or.inr ⟨h1, h2, h3⟩))).le

private lemma Param.le_tr_minParam2 {n : ℕ} (hn : 4 ≤ n) (p : Param 2 n) :
    p.tr ≤ (minParam2 n hn).tr := by
  cases p with
  | g3 _ _ h => omega
  | g1 k a b hk ha hb hab hn1 =>
    refine Param.le_tr_of_key_le (by simp) trivial (minParam2_isA n hn) ?_
    have : 3 ≤ a + b := by rcases eq_or_lt_of_le ha with rfl | _ <;> omega
    unfold minParam2; split_ifs with h0 h1 <;> dsimp only [Param.key] <;> omega
  | g2 k a b ha hb hn1 =>
    refine Param.le_tr_of_key_le (by simp) trivial (minParam2_isA n hn) ?_
    unfold minParam2; split_ifs with h0 h1 <;> dsimp only [Param.key] <;> omega

private lemma Param.le_tr_minParam3 {n : ℕ} (hn : 5 ≤ n) (p : Param 3 n) :
    p.tr ≤ (minParam3 n hn).tr := by
  have hA : ∀ q : Param 3 n, q.isA → q.tr ≤ (minParam3 n hn).tr := fun q hq ↦ by
    refine Param.le_tr_of_key_le (by simp) hq (minParam3_isA n hn) ?_
    cases q with
    | g3 => cases hq
    | g1 k a b hk ha hb hab hn1 =>
      have : 4 ≤ a + b := by
        rcases eq_or_lt_of_le ha with rfl | _
        · omega
        · rcases eq_or_lt_of_le (show 2 ≤ a by omega) with rfl | _ <;> omega
      unfold minParam3; split_ifs with h0 h1 h2 <;> dsimp only [Param.key] <;> omega
    | g2 k a b ha hb hn1 =>
      unfold minParam3; split_ifs with h0 h1 h2 <;> dsimp only [Param.key] <;> omega
  cases p with
  | g1 | g2 => exact hA _ trivial
  | g3 k a _ hk ha hn1 =>
    rw [(g3_bracket hk ha hn1).1]; exact hA (g3LowerParam k a hk ha hn1) trivial

private lemma Param.edges_le_max {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hn : lam + 2 ≤ n) (p : Param lam n) : p.edges ≤ (maxParam lam n hn).edges := by
  rcases Param.compare_all hlam p (maxParam lam n hn) with ⟨_, heq⟩ | ⟨hlt, _⟩ | ⟨hlt, htr⟩
  · exact heq.le
  · exact hlt.le
  · exfalso
    have hm_tr : (maxParam lam n hn).tr = n := by dsimp [maxParam, Param.tr]; omega
    by_cases hp : p.isA
    · have := (Param.eq_of_tr_eq_A hlam (p := p) (q := maxParam lam n hn) hp
        (maxParam_isA lam n hn)
        ((le_antisymm (htr.trans_eq hm_tr) (Param.tr_min _)).trans hm_tr.symm)).2
      omega
    · cases p with
      | g1 | g2 => exact absurd trivial hp
      | g3 k a _ hk ha hn1 => rw [hm_tr] at htr; dsimp only [Param.tr] at htr; nlinarith

private lemma Param.min_le_edges {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (q p : Param lam n) (hq : q.isA) (htr_max : ∀ r : Param lam n, r.tr ≤ q.tr) :
    q.edges ≤ p.edges := by
  rcases Param.compare_all hlam q p with ⟨_, heq⟩ | ⟨hlt, _⟩ | ⟨hlt, htr⟩
  · exact heq.le
  · exact hlt.le
  · exfalso
    have heq_tr : p.tr = q.tr := le_antisymm (htr_max p) htr
    by_cases hp : p.isA
    · have := (Param.eq_of_tr_eq_A hlam (p := p) (q := q) hp hq heq_tr).2; omega
    · cases p with
      | g1 | g2 => exact absurd trivial hp
      | g3 k a hlam3 hk ha hn1 =>
        cases hlam3
        have ⟨htr1, _, he1, _⟩ := g3_bracket hk ha hn1
        have := (Param.eq_of_tr_eq_A hlam (p := g3LowerParam k a hk ha hn1) (q := q)
          trivial hq (htr1.symm.trans heq_tr)).2
        omega

/-- Lemma 4.2(c) size bounds for `λ = 2`. -/
theorem IsLambdaPathComplete.card_edgeFinset_bounds_two {n : ℕ} {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hV : Fintype.card V = n)
    (hH : IsLambdaPathComplete 2 H) :
    (5 : ℝ) / 3 * (n : ℝ) - eps2 n ≤ (H.edgeFinset.card : ℝ) ∧
      H.edgeFinset.card ≤ n.choose 2 - 1 := by
  have hn : 4 ≤ n := by rw [← hV]; exact hH.order_ge (by simp)
  obtain ⟨p, ⟨e⟩⟩ := exists_param_of_isLambdaPathComplete hV hH
  have hm : H.edgeFinset.card = p.edges := by
    classical exact e.card_edgeFinset_eq.trans p.card_edgeFinset
  rw [hm]; refine ⟨?_, ?_⟩
  · rw [← minParam2_edges_real n hn]
    exact_mod_cast Param.min_le_edges (by simp) (minParam2 n hn) p (minParam2_isA n hn)
      (Param.le_tr_minParam2 hn)
  · rw [← maxParam_edges 2 n (by simp) hn]; exact Param.edges_le_max (by simp) hn p

/-- Lemma 4.2(c) size bounds for `λ = 3`. -/
theorem IsLambdaPathComplete.card_edgeFinset_bounds_three {n : ℕ} {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hV : Fintype.card V = n)
    (hH : IsLambdaPathComplete 3 H) :
    (9 : ℝ) / 4 * (n : ℝ) - eps3 n ≤ (H.edgeFinset.card : ℝ) ∧
      H.edgeFinset.card ≤ n.choose 2 - 1 := by
  have hn : 5 ≤ n := by rw [← hV]; exact hH.order_ge (by simp)
  obtain ⟨p, ⟨e⟩⟩ := exists_param_of_isLambdaPathComplete hV hH
  have hm : H.edgeFinset.card = p.edges := by
    classical exact e.card_edgeFinset_eq.trans p.card_edgeFinset
  rw [hm]; refine ⟨?_, ?_⟩
  · rw [← minParam3_edges_real n hn]
    exact_mod_cast Param.min_le_edges (by simp) (minParam3 n hn) p (minParam3_isA n hn)
      (Param.le_tr_minParam3 hn)
  · rw [← maxParam_edges 3 n (by simp) hn]; exact Param.edges_le_max (by simp) hn p

private noncomputable def Param.toFinGraph {lam n : ℕ} (p : Param lam n) : SimpleGraph (Fin n) :=
  (cliqueListSeqSum p.blocks).comap (Fintype.equivFinOfCardEq p.card_verts).symm

private lemma Param.toFinGraph_iso {lam n : ℕ} (p : Param lam n) :
    Nonempty (p.toFinGraph ≃g cliqueListSeqSum p.blocks) :=
  ⟨Iso.comap (Fintype.equivFinOfCardEq p.card_verts).symm (cliqueListSeqSum p.blocks)⟩

private lemma Param.toFinGraph_props {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (p : Param lam n) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsLambdaPathComplete lam H ∧ H.edgeFinset.card = p.edges ∧
      H.remoteness = (p.tr : ℝ) / ((n : ℝ) - 1) := by
  classical
  obtain ⟨e⟩ := p.toFinGraph_iso
  refine ⟨p.toFinGraph, Classical.decRel _, p.isLambdaPathComplete.iso e.symm,
    e.card_edgeFinset_eq.trans p.card_edgeFinset, ?_⟩
  rw [e.remoteness_eq, remoteness_def, p.card_verts, p.maxTransmission hlam]

/-- Attainment of the minimum size in Lemma 4.2(c) for `λ = 2` and `4 ≤ n`. -/
theorem exists_isLambdaPathComplete_min_size_two {n : ℕ} (hn : 4 ≤ n) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsLambdaPathComplete 2 H ∧ (H.edgeFinset.card : ℝ) = (5 : ℝ) / 3 * (n : ℝ) - eps2 n := by
  obtain ⟨H, inst, hH, hm, _⟩ := (minParam2 n hn).toFinGraph_props (by simp)
  exact ⟨H, inst, hH, by rw [hm, minParam2_edges_real n hn]⟩

/-- Attainment of the minimum size in Lemma 4.2(c) for `λ = 3` and `5 ≤ n`. -/
theorem exists_isLambdaPathComplete_min_size_three {n : ℕ} (hn : 5 ≤ n) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsLambdaPathComplete 3 H ∧ (H.edgeFinset.card : ℝ) = (9 : ℝ) / 4 * (n : ℝ) - eps3 n := by
  obtain ⟨H, inst, hH, hm, _⟩ := (minParam3 n hn).toFinGraph_props (by simp)
  exact ⟨H, inst, hH, by rw [hm, minParam3_edges_real n hn]⟩

/-- Attainment of the maximum size `n.choose 2 - 1` in Lemma 4.2(c) for `lam ∈ {2, 3}` and
`lam + 2 ≤ n`. -/
theorem exists_isLambdaPathComplete_max_size {lam n : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hn : lam + 2 ≤ n) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsLambdaPathComplete lam H ∧ H.edgeFinset.card = n.choose 2 - 1 := by
  obtain ⟨H, inst, hH, hm, _⟩ := (maxParam lam n hn).toFinGraph_props hlam
  exact ⟨H, inst, hH, hm.trans (maxParam_edges lam n hlam hn)⟩

/-- Upper bound on the remoteness of any `2`-edge-connected path-complete graph of order `n`
(evaluating the maximum-remoteness graph of minimum size in Corollary 4.4(a)). -/
theorem IsLambdaPathComplete.remoteness_le_of_two {n : ℕ} {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hV : Fintype.card V = n) (hH : IsLambdaPathComplete 2 H) :
    H.remoteness ≤
      if n % 3 = 0 ∨ n % 3 = 1 then (n : ℝ) / 3
      else (n : ℝ) / 3 - 2 / (3 * ((n : ℝ) - 1)) := by
  have hn : 4 ≤ n := by rw [← hV]; exact hH.order_ge (by simp)
  obtain ⟨p, ⟨e⟩⟩ := exists_param_of_isLambdaPathComplete hV hH
  have hden : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [e.remoteness_eq, remoteness_def, p.card_verts, p.maxTransmission (by simp),
    ← minParam2_remoteness_real n hn]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Param.le_tr_minParam2 hn p) hden

/-- Upper bound on the remoteness of any `3`-edge-connected path-complete graph of order `n`
(evaluating the maximum-remoteness graph of minimum size in Corollary 4.4(b)). -/
theorem IsLambdaPathComplete.remoteness_le_of_three {n : ℕ} {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hV : Fintype.card V = n) (hH : IsLambdaPathComplete 3 H) :
    H.remoteness ≤
      if n % 4 = 0 ∨ n % 4 = 1 then (n : ℝ) / 4
      else if n % 4 = 2 then (n : ℝ) / 4 - 1 / (2 * ((n : ℝ) - 1))
      else (n : ℝ) / 4 - 3 / (2 * ((n : ℝ) - 1)) := by
  have hn : 5 ≤ n := by rw [← hV]; exact hH.order_ge (by simp)
  obtain ⟨p, ⟨e⟩⟩ := exists_param_of_isLambdaPathComplete hV hH
  have hden : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [e.remoteness_eq, remoteness_def, p.card_verts, p.maxTransmission (by simp),
    ← minParam3_remoteness_real n hn]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Param.le_tr_minParam3 hn p) hden

/-- Attainment of the maximum remoteness (and minimum size) among `2`-edge-connected path-complete
graphs of order `n ≥ 4` (supporting sharpness of Corollary 4.4(a)). -/
theorem exists_isLambdaPathComplete_max_remoteness_two {n : ℕ} (hn : 4 ≤ n) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsLambdaPathComplete 2 H ∧
      (H.edgeFinset.card : ℝ) = (5 : ℝ) / 3 * (n : ℝ) - eps2 n ∧
      H.remoteness =
        if n % 3 = 0 ∨ n % 3 = 1 then (n : ℝ) / 3
        else (n : ℝ) / 3 - 2 / (3 * ((n : ℝ) - 1)) := by
  obtain ⟨H, inst, hH, hm, hr⟩ := (minParam2 n hn).toFinGraph_props (by simp)
  exact ⟨H, inst, hH, by rw [hm, minParam2_edges_real n hn],
    hr.trans (minParam2_remoteness_real n hn)⟩

/-- Attainment of the maximum remoteness (and minimum size) among `3`-edge-connected path-complete
graphs of order `n ≥ 5` (supporting sharpness of Corollary 4.4(b)). -/
theorem exists_isLambdaPathComplete_max_remoteness_three {n : ℕ} (hn : 5 ≤ n) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsLambdaPathComplete 3 H ∧
      (H.edgeFinset.card : ℝ) = (9 : ℝ) / 4 * (n : ℝ) - eps3 n ∧
      H.remoteness =
        if n % 4 = 0 ∨ n % 4 = 1 then (n : ℝ) / 4
        else if n % 4 = 2 then (n : ℝ) / 4 - 1 / (2 * ((n : ℝ) - 1))
        else (n : ℝ) / 4 - 3 / (2 * ((n : ℝ) - 1)) := by
  obtain ⟨H, inst, hH, hm, hr⟩ := (minParam3 n hn).toFinGraph_props (by simp)
  exact ⟨H, inst, hH, by rw [hm, minParam3_edges_real n hn],
    hr.trans (minParam3_remoteness_real n hn)⟩

/-- Lemma 4.2(c) gap bound: for every `m` between the minimum and maximum sizes of a
`lam`-edge-connected path-complete graph of order `n` (`lam ∈ {2, 3}`, `lam + 2 ≤ n`), there
exists such a graph of size in `[m, m + lam - 1]`. -/
theorem exists_isLambdaPathComplete_size_gap {lam n m : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hn : lam + 2 ≤ n)
    (hmin : (if lam = 2 then (5 : ℝ) / 3 * (n : ℝ) - eps2 n
      else (9 : ℝ) / 4 * (n : ℝ) - eps3 n) ≤ (m : ℝ))
    (hmax : m ≤ n.choose 2 - 1) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsLambdaPathComplete lam H ∧ m ≤ H.edgeFinset.card ∧
        H.edgeFinset.card ≤ m + lam - 1 := by
  have hchain : ∀ (p0 : Param lam n) (hA : p0.isA), p0.edges ≤ m →
      ∃ p : Param lam n, m ≤ p.edges ∧ p.edges ≤ m + lam - 1 := by
    intro p0 hA hle0
    have htr0 : n ≤ p0.tr := p0.tr_min
    have hex : ∃ d : ℕ, d ≤ p0.tr - n ∧ m ≤ (p0.iterStepA hlam hA d).edges := by
      refine ⟨p0.tr - n, le_rfl, ?_⟩
      have hsp := p0.iterStepA_spec hlam (p0.tr - n) hA (by omega)
      have hm_tr : (maxParam lam n hn).tr = n := by dsimp [maxParam, Param.tr]; omega
      have heq := (Param.eq_of_tr_eq_A hlam (p := p0.iterStepA hlam hA (p0.tr - n))
        (q := maxParam lam n hn) hsp.1 (maxParam_isA lam n hn) (by omega)).2
      rw [heq, maxParam_edges lam n hlam hn]; exact hmax
    classical
    set d := Nat.find hex with hd_def
    obtain ⟨hd_le, hd_ge⟩ := Nat.find_spec hex
    rw [← hd_def] at hd_le hd_ge
    refine ⟨p0.iterStepA hlam hA d, hd_ge, ?_⟩
    cases hd : d with
    | zero =>
      rw [hd] at hd_ge
      dsimp only [Param.iterStepA] at hd_ge ⊢
      rcases hlam with rfl | rfl <;> omega
    | succ d' =>
      have hlt : ¬ (d' ≤ p0.tr - n ∧ m ≤ (p0.iterStepA hlam hA d').edges) :=
        Nat.find_min hex (by omega)
      have hsp' := p0.iterStepA_spec hlam d' hA (by omega)
      have hne' : (p0.iterStepA hlam hA d').key ≠ (0, 1, 1) := fun h ↦ by
        have := ((p0.iterStepA hlam hA d').key_eq_base_iff hlam hsp'.1).mp h; omega
      have hstep := (p0.iterStepA hlam hA d').stepA_spec hlam hsp'.1 hne'
      rw [p0.iterStepA_succ hlam d' hA (by omega)]; rcases hlam with rfl | rfl <;> omega
  rcases hlam with rfl | rfl
  · simp only [↓reduceIte] at hmin
    have hle0 : (minParam2 n hn).edges ≤ m := by
      exact_mod_cast (minParam2_edges_real n hn).symm ▸ hmin
    obtain ⟨p, h1, h2⟩ := hchain (minParam2 n hn) (minParam2_isA n hn) hle0
    obtain ⟨H, inst, hH, hm, _⟩ := p.toFinGraph_props (by simp)
    exact ⟨H, inst, hH, hm ▸ h1, hm ▸ h2⟩
  · simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hmin
    have hle0 : (minParam3 n hn).edges ≤ m := by
      exact_mod_cast (minParam3_edges_real n hn).symm ▸ hmin
    obtain ⟨p, h1, h2⟩ := hchain (minParam3 n hn) (minParam3_isA n hn) hle0
    obtain ⟨H, inst, hH, hm, _⟩ := p.toFinGraph_props (by simp)
    exact ⟨H, inst, hH, hm ▸ h1, hm ▸ h2⟩

/-! ### 3. The Extremal Graph `PK^\lambda_{n, m}` -/

private lemma exists_size_ge {lam n m : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hn : lam + 2 ≤ n) (hm : m ≤ n.choose 2 - 1) :
    ∃ s : ℕ, ∃ p : Param lam n, p.edges = s ∧ m ≤ s :=
  ⟨(maxParam lam n hn).edges, maxParam lam n hn, rfl, by rwa [maxParam_edges lam n hlam hn]⟩

private noncomputable def pkParam (lam n m : ℕ) (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hn : lam + 2 ≤ n) (hm : m ≤ n.choose 2 - 1) : Param lam n := by
  classical exact Classical.choose (Nat.find_spec (exists_size_ge hlam hn hm))

private lemma pkParam_spec (lam n m : ℕ) (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hn : lam + 2 ≤ n) (hm : m ≤ n.choose 2 - 1) :
    m ≤ (pkParam lam n m hlam hn hm).edges ∧
      ∀ p : Param lam n, m ≤ p.edges → (pkParam lam n m hlam hn hm).edges ≤ p.edges := by
  classical
  have hex := exists_size_ge hlam hn hm
  have hspec := Classical.choose_spec (Nat.find_spec hex)
  have heq : (pkParam lam n m hlam hn hm).edges = Nat.find hex := hspec.1
  exact ⟨heq.symm ▸ hspec.2, fun p hp ↦ heq.symm ▸ Nat.find_min' hex ⟨p, rfl, hp⟩⟩

/-- The extremal `lam`-edge-connected path-complete graph `PK^\lambda_{n, m}` of order `n` and
minimum size at least `m` (for `lam ∈ {2, 3}`, `lam + 2 ≤ n`, `m ≤ n.choose 2 - 1`; totalized
to `⊥` outside this domain). -/
noncomputable def pkLambda (lam n m : ℕ) : SimpleGraph (Fin n) :=
  if h : (lam = 2 ∨ lam = 3) ∧ lam + 2 ≤ n ∧ m ≤ n.choose 2 - 1 then
    (pkParam lam n m (by rcases h.1 with rfl | rfl <;> simp) h.2.1 h.2.2).toFinGraph
  else ⊥

/-- Decidable adjacency instance for `pkLambda`. -/
noncomputable instance instDecidableRelPkLambdaAdj (lam n m : ℕ) :
    DecidableRel (pkLambda lam n m).Adj := Classical.decRel _

private lemma pkLambda_eq_toFinGraph {lam n m : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hn : lam + 2 ≤ n) (hm : m ≤ n.choose 2 - 1) :
    pkLambda lam n m = (pkParam lam n m hlam hn hm).toFinGraph := by
  have hcond : (lam = 2 ∨ lam = 3) ∧ lam + 2 ≤ n ∧ m ≤ n.choose 2 - 1 :=
    ⟨by rcases hlam with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl], hn, hm⟩
  rw [pkLambda, dite_eq_left_of_eq_true (eq_true hcond)]

private lemma pkLambda_min_and_remoteness_ge {lam n m : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hn : lam + 2 ≤ n) (hm : m ≤ n.choose 2 - 1)
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hV : Fintype.card V = n) (hH : IsLambdaPathComplete lam H) (hmH : m ≤ H.edgeFinset.card) :
    (pkLambda lam n m).edgeFinset.card ≤ H.edgeFinset.card ∧
      H.remoteness ≤ (pkLambda lam n m).remoteness := by
  obtain ⟨epk⟩ := (pkParam lam n m hlam hn hm).toFinGraph_iso
  have epk' : pkLambda lam n m ≃g cliqueListSeqSum (pkParam lam n m hlam hn hm).blocks :=
    pkLambda_eq_toFinGraph hlam hn hm ▸ epk
  have hpc : IsLambdaPathComplete lam (pkLambda lam n m) :=
    (pkParam lam n m hlam hn hm).isLambdaPathComplete.iso epk'.symm
  have hcard_pk : (pkLambda lam n m).edgeFinset.card = (pkParam lam n m hlam hn hm).edges := by
    let _ : DecidableRel (cliqueListSeqSum (pkParam lam n m hlam hn hm).blocks).Adj :=
      Classical.decRel _
    exact epk'.card_edgeFinset_eq.trans (pkParam lam n m hlam hn hm).card_edgeFinset
  have hsp := pkParam_spec lam n m hlam hn hm
  obtain ⟨p, ⟨eH⟩⟩ := exists_param_of_isLambdaPathComplete hV hH
  have hmH' : H.edgeFinset.card = p.edges := by
    let _ : DecidableRel (cliqueListSeqSum p.blocks).Adj := Classical.decRel _
    exact eH.card_edgeFinset_eq.trans p.card_edgeFinset
  have hle : (pkLambda lam n m).edgeFinset.card ≤ H.edgeFinset.card := by
    rw [hcard_pk, hmH']; exact hsp.2 p (hmH' ▸ hmH)
  refine ⟨hle, ?_⟩
  by_cases hiso : Nonempty (pkLambda lam n m ≃g H)
  · obtain ⟨f⟩ := hiso; exact f.remoteness_eq.ge
  · rcases hpc.card_edgeFinset_lt_and_remoteness_ge_or_symm hlam (Fintype.card_fin n) hV hH
        hiso with ⟨_, hrem⟩ | ⟨hlt, _⟩
    · exact hrem
    · omega

/-- Complete specification of `pkLambda lam n m` for `lam ∈ {2, 3}`, `lam + 2 ≤ n`, and
`m ≤ n.choose 2 - 1`: path-completeness, `lam`-edge-connectivity, non-completeness, size at least
`m`, minimality of size and maximality of remoteness among all `lam`-edge-connected path-complete
graphs of order `n` and size at least `m`, gap bound `≤ m + lam - 1` above the minimum size, and
uniqueness up to graph isomorphism. -/
theorem pkLambda_spec {lam n m : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ)) (hn : lam + 2 ≤ n)
    (hm : m ≤ n.choose 2 - 1) :
    IsLambdaPathComplete lam (pkLambda lam n m) ∧
    (pkLambda lam n m).IsEdgeConnected lam ∧
    pkLambda lam n m ≠ ⊤ ∧
    m ≤ (pkLambda lam n m).edgeFinset.card ∧
    (∀ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
      Fintype.card V = n → IsLambdaPathComplete lam H → m ≤ H.edgeFinset.card →
      (pkLambda lam n m).edgeFinset.card ≤ H.edgeFinset.card ∧
        H.remoteness ≤ (pkLambda lam n m).remoteness) ∧
    ((if lam = 2 then (5 : ℝ) / 3 * (n : ℝ) - eps2 n
        else (9 : ℝ) / 4 * (n : ℝ) - eps3 n) ≤ (m : ℝ) →
      (pkLambda lam n m).edgeFinset.card ≤ m + lam - 1) ∧
    (∀ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
      Fintype.card V = n → IsLambdaPathComplete lam H →
      H.edgeFinset.card = (pkLambda lam n m).edgeFinset.card →
      Nonempty (H ≃g pkLambda lam n m)) := by
  obtain ⟨epk⟩ := (pkParam lam n m hlam hn hm).toFinGraph_iso
  have epk' : pkLambda lam n m ≃g cliqueListSeqSum (pkParam lam n m hlam hn hm).blocks :=
    pkLambda_eq_toFinGraph hlam hn hm ▸ epk
  have hpc : IsLambdaPathComplete lam (pkLambda lam n m) :=
    (pkParam lam n m hlam hn hm).isLambdaPathComplete.iso epk'.symm
  have hcard_pk : (pkLambda lam n m).edgeFinset.card = (pkParam lam n m hlam hn hm).edges := by
    let _ : DecidableRel (cliqueListSeqSum (pkParam lam n m hlam hn hm).blocks).Adj :=
      Classical.decRel _
    exact epk'.card_edgeFinset_eq.trans (pkParam lam n m hlam hn hm).card_edgeFinset
  have hsp := pkParam_spec lam n m hlam hn hm
  refine ⟨hpc, hpc.isEdgeConnected hlam, hpc.ne_top hlam, hcard_pk ▸ hsp.1,
    fun H _ hV hH hmH ↦ pkLambda_min_and_remoteness_ge hlam hn hm H hV hH hmH, ?_, ?_⟩
  · intro hmin
    obtain ⟨H, inst, hH, hm1, hm2⟩ := exists_isLambdaPathComplete_size_gap hlam hn hmin hm
    exact (pkLambda_min_and_remoteness_ge hlam hn hm H (Fintype.card_fin n) hH hm1).1.trans hm2
  · intro V _ H _ hV hH heq
    exact hH.iso_of_card_edgeFinset_eq hlam hV (Fintype.card_fin n) hpc heq

end Papers.arxiv_2405_15058
