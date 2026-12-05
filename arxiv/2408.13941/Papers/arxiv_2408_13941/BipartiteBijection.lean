module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyao Xiong, "Generalizations of wreath
   product identities via Garsia-Gessel bijections", arXiv:2408.13941,
   https://arxiv.org/abs/2408.13941. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13941.FirstBijection

/-!
# Colored Bipartite Partitions, the Second Bijection, and Column-Multiplicity Encoding

This module formalizes Definition 4.1, Example 4.2, Lemma 4.3, Theorem 4.4, and the column
multiplicity encoding `BipartiteCol` of Tingyao Xiong's paper on wreath product identities under
standard Lean axioms:

* Color weight invariance `colWeight_symInv` ($\mathrm{col}(\gamma^{-1}) = \mathrm{col}(\gamma)$).
* Literal Definition 4.1 (`IsRawColoredBipartite`) and counterexamples
  `rawBipartite_r2_n1_counterexample` and `example_4_2_first_array_not_inv_compatible` demonstrating
  that omitting the $i = 0$ boundary condition ($g_1 = 0 \implies cf_1 = 0$) violates
  $\gamma^{-1}$-compatibility in Lemma 4.3(2).
* Repaired $i = 0$-anchored colored bipartite partitions `IsColoredBipartite` and
  `ColoredBipartite r n` ($\mathfrak{B}(r, n)$), Lemma 4.3
  (`IsColoredBipartite.isCompatible_toPartition` and `IsColoredBipartite.isCompatible_symInv_top`),
  Theorem 4.4 (`secondBijection`), and the column-multiplicity equivalence
  `boundedBipartiteEquivMultiplicity` on `BipartiteCol r k₁ k₂`.

## Main declarations

* `colWeight_symInv`.
* `IsRawColoredBipartite`, `rawBipartite_r2_n1_counterexample`,
  `example_4_2_first_array_not_inv_compatible`.
* `IsColoredBipartite`, `ColoredBipartite`, `example_4_2_anchored_witness`.
* `IsColoredBipartite.isCompatible_toPartition`, `IsColoredBipartite.isCompatible_symInv_top`,
  `compatiblePartitionEquivFiber`, `secondBijection`.
* `BipartiteCol`, `boundedBipartiteEquivMultiplicity`, `weights_boundedBipartiteEquivMultiplicity`.

## Source correspondence

- `main.tex` (Section 4, lines 603--687):
  - `\label{ball}`: `IsRawColoredBipartite`, `IsColoredBipartite`, `ColoredBipartite`.
  - `\label{ball example}`: `example_4_2_first_array_not_inv_compatible`,
    `example_4_2_anchored_witness`.
  - `\label{compatible}`: `IsColoredBipartite.isCompatible_toPartition`,
    `IsColoredBipartite.isCompatible_symInv_top`.
  - `\label{second bijection}`: `compatiblePartitionEquivFiber`, `secondBijection`,
    `secondBijection_maxVal_bot`, `secondBijection_weight_bot`, `secondBijection_colWeight_bot`.
-/

@[expose] public section

namespace Papers.arxiv_2408_13941

private lemma lt_asymm_of'' {α : Type*} (O : LinearOrder α) {a b : α} (h : O.lt a b) : ¬ O.lt b a :=
  @lt_asymm α O.toPreorder a b h
private lemma lt_trans_of'' {α : Type*} (O : LinearOrder α) {a b c : α}
    (hab : O.lt a b) (hbc : O.lt b c) : O.lt a c := @lt_trans α O.toPreorder a b c hab hbc
private lemma lt_trichotomy_of'' {α : Type*} (O : LinearOrder α) (a b : α) :
    O.lt a b ∨ a = b ∨ O.lt b a := @lt_trichotomy α O a b

private lemma toColoredPerm_colorVec'' {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (f : ColoredSeq r n) (k : Fin n) :
    (toColoredPerm O f).colorVec k = (f ((toColoredPerm O f).perm k)).color :=
  ((toColoredPerm_eq_iff O f (toColoredPerm O f)).mp rfl).1 k

private lemma monotone_val_toColoredPerm'' {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (f : ColoredSeq r n) {a b : Fin n} (hab : a ≤ b) :
    (f ((toColoredPerm O f).perm a)).val ≤ (f ((toColoredPerm O f).perm b)).val :=
  ((toColoredPerm_eq_iff O f (toColoredPerm O f)).mp rfl).2.1 hab

private lemma lt_entry_toColoredPerm_of_val_eq'' {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (f : ColoredSeq r n) {a b : Fin n} (hab : a < b)
    (hval : (f ((toColoredPerm O f).perm a)).val = (f ((toColoredPerm O f).perm b)).val) :
    O.lt ((toColoredPerm O f).entry a) ((toColoredPerm O f).entry b) :=
  ((toColoredPerm_eq_iff O f (toColoredPerm O f)).mp rfl).2.2 a b hab hval

/-! ### Symbolic inverse color weight invariance and Definition 4.1 -/

/-- Color weight invariance under symbolic inversion:
$\mathrm{col}(\gamma^{-1}) = \mathrm{col}(\gamma)$. -/
theorem colWeight_symInv {r n : ℕ} (γ : ColoredPerm r n) :
    γ.symInv.colWeight = γ.colWeight :=
  ColoredPerm.colWeight_symInv γ

/-- Literal Definition 4.1: weak column-lexicographic ordering on
$(g, f) \in \mathscr{P}_n \times \mathbb{N}_0^{r, n}$ under the Adin--Roichman order on
$\mathbb{N}_0^r$, without the $i = 0$ boundary condition $g_1 = 0 \implies cf_1 = 0$. -/
def IsRawColoredBipartite (r n : ℕ) (g : PartitionLen n) (f : ColoredSeq r n) : Prop :=
  ∀ i : Fin (n - 1),
    g.parts ⟨i.val, by omega⟩ < g.parts ⟨i.val + 1, by omega⟩ ∨
      (g.parts ⟨i.val, by omega⟩ = g.parts ⟨i.val + 1, by omega⟩ ∧
        (arColoredNatOrder r).le (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))

instance instDecidableIsRawColoredBipartite (r n : ℕ) (g : PartitionLen n) (f : ColoredSeq r n) :
    Decidable (IsRawColoredBipartite r n g f) := by
  unfold IsRawColoredBipartite
  let _ : LinearOrder (ColoredNat r) := arColoredNatOrder r
  infer_instance

/-- Counterexample showing that literal Definition 4.1 fails Lemma 4.3(2) at $r = 2, n = 1$:
$g = (0)$ and $f = (1^1)$ satisfy `IsRawColoredBipartite`, yet $0 \in \mathrm{Des}(\gamma(f)^{-1})$
while $g_0 = g_1 = 0$. -/
theorem rawBipartite_r2_n1_counterexample :
    let g : PartitionLen 1 := ⟨![0], fun a b _ ↦ by fin_cases a; fin_cases b; exact le_rfl⟩
    let f : ColoredSeq 2 1 := ![⟨1, 1, by decide⟩]
    IsRawColoredBipartite 2 1 g f ∧
      ¬ g.IsCompatible (arLinearOrder 2 1) (toColoredPerm (arLinearOrder 2 1) f).symInv := by
  intro g f
  refine ⟨fun i ↦ Fin.elim0 i, fun hcompat ↦ ?_⟩
  have hγ : toColoredPerm (arLinearOrder 2 1) f = ⟨1, ![1]⟩ := by
    rw [toColoredPerm_eq_iff]
    exact ⟨fun k ↦ by fin_cases k; decide,
      fun a b _ ↦ by fin_cases a; fin_cases b; exact le_rfl,
      fun a b hab _ ↦ by fin_cases a; fin_cases b; exact absurd hab (by decide)⟩
  have hdes : (0 : Fin 1) ∈
      descentSet (arLinearOrder 2 1) (toColoredPerm (arLinearOrder 2 1) f).symInv := by
    rw [hγ]; decide
  exact absurd (hcompat 0 hdes) (by decide)

/-- Counterexample showing that the first array $\left[\begin{smallmatrix} 0 & 1 & 1 & 1 \\
2^1 & 2^2 & 2^2 & 3^1 \end{smallmatrix}\right]$ of Example 4.2
satisfies literal Definition 4.1 yet fails Lemma 4.3(2): $\gamma(f) = (2^2, 3^2, 1^1, 4^1)$ has
$\gamma(f)^{-1} = (3^1, 1^2, 2^2, 4^1)$ with $0 \in \mathrm{Des}(\gamma(f)^{-1})$, violating
$g_0 < g_1$. -/
theorem example_4_2_first_array_not_inv_compatible :
    let g : PartitionLen 4 := ⟨![0, 1, 1, 1], by decide⟩
    let f : ColoredSeq 3 4 :=
      ![⟨2, 1, by decide⟩, ⟨2, 2, by decide⟩, ⟨2, 2, by decide⟩, ⟨3, 1, by decide⟩]
    IsRawColoredBipartite 3 4 g f ∧
      ¬ g.IsCompatible (arLinearOrder 3 4) (toColoredPerm (arLinearOrder 3 4) f).symInv := by
  intro g f
  refine ⟨by decide, fun hcompat ↦ ?_⟩
  have hγ : toColoredPerm (arLinearOrder 3 4) f =
      ⟨mkPermFin ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide), ![2, 2, 1, 1]⟩ := by
    rw [toColoredPerm_eq_iff]
    refine ⟨fun k ↦ by fin_cases k <;> decide,
      fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide,
      fun a b hab hval ↦ by
        fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) | exact absurd hval (by decide) | decide⟩
  have hdes : (0 : Fin 4) ∈
      descentSet (arLinearOrder 3 4) (toColoredPerm (arLinearOrder 3 4) f).symInv := by
    rw [hγ]; decide
  exact absurd (hcompat 0 hdes) (by decide)

/-- Repaired $i = 0$-anchored Definition 4.1: `IsRawColoredBipartite` together
with the $0$-th column anchor $g_1 = 0 \implies cf_1 = 0$. -/
def IsColoredBipartite (r n : ℕ) (g : PartitionLen n) (f : ColoredSeq r n) : Prop :=
  IsRawColoredBipartite r n g f ∧
    (∀ h : 0 < n, g.parts ⟨0, h⟩ = 0 → (f ⟨0, h⟩).color.val = 0)

instance instDecidableIsColoredBipartite (r n : ℕ) (g : PartitionLen n) (f : ColoredSeq r n) :
    Decidable (IsColoredBipartite r n g f) := by
  unfold IsColoredBipartite; infer_instance

/-- Every column $t$ of an anchored colored bipartite partition satisfies
$g_t = 0 \implies cf_t = 0$. -/
theorem IsColoredBipartite.color_eq_zero_of_top_eq_zero {r n : ℕ} {g : PartitionLen n}
    {f : ColoredSeq r n} (hB : IsColoredBipartite r n g f) (t : Fin n)
    (ht : g.parts t = 0) : (f t).color.val = 0 := by
  rcases n with _ | m
  · exact Fin.elim0 t
  · have hle0 : g.parts 0 ≤ g.parts t := g.monotone (Fin.zero_le t)
    have hf0 : (f 0).color.val = 0 :=
      hB.2 (Nat.succ_pos m) (Nat.eq_zero_of_le_zero (hle0.trans (le_of_eq ht)))
    clear hle0; revert t; intro t ht
    induction hk : t.val generalizing t with
    | zero => have ht0 : t = 0 := Fin.ext hk; rw [ht0]; exact hf0
    | succ d ih =>
      have hd_lt : d < m + 1 := by have := t.isLt; omega
      let prev : Fin (m + 1) := ⟨d, hd_lt⟩
      have hle_prev : g.parts prev ≤ g.parts t := g.monotone (Fin.le_def.mpr (by simp [prev, hk]))
      have hc_prev : (f prev).color.val = 0 :=
        ih prev (Nat.eq_zero_of_le_zero (hle_prev.trans (le_of_eq ht))) rfl
      have hstep := hB.1 ⟨d, by omega⟩
      have hprev_eq : (⟨d, by omega⟩ : Fin (m + 1)) = prev := rfl
      have hnext_eq : (⟨d + 1, by omega⟩ : Fin (m + 1)) = t := Fin.ext hk.symm
      rw [hprev_eq, hnext_eq] at hstep
      rcases hstep with hlt | ⟨_, hle⟩
      · omega
      · rw [arColoredNatOrder_le_iff] at hle
        rcases hle with hclt | ⟨hceq, _⟩
        · omega
        · exact (congrArg Fin.val hceq).symm.trans hc_prev

/-- The set $\mathfrak{B}(r, n)$ of anchored colored bipartite partitions
$\left[\begin{smallmatrix} g \\ f \end{smallmatrix}\right] \in \mathscr{P}_n \times
\mathbb{N}_0^{r, n}$. -/
@[ext]
structure ColoredBipartite (r n : ℕ) where
  /-- Top partition $g = (g_1 \le \dots \le g_n) \in \mathscr{P}_n$. -/
  top : PartitionLen n
  /-- Bottom colored integer sequence $f = (f_1^{cf_1}, \dots, f_n^{cf_n})$. -/
  bot : ColoredSeq r n
  /-- Anchored colored bipartite partition condition (`IsColoredBipartite`). -/
  valid : IsColoredBipartite r n top bot
  deriving DecidableEq

namespace ColoredBipartite

/-- Finiteness of the bounded subset $\mathfrak{B}(k_1, k_2) = \{B \in \mathfrak{B}(r, n) \mid
\max(g) \le k_1 \wedge \max(f) \le k_2\}$. -/
instance instFintypeBounded (r n k₁ k₂ : ℕ) :
    Fintype {B : ColoredBipartite r n // B.top.maxVal ≤ k₁ ∧ B.bot.maxVal ≤ k₂} :=
  Fintype.ofEquiv
    {p : {g : PartitionLen n // g.maxVal ≤ k₁} × {f : ColoredSeq r n // f.maxVal ≤ k₂} //
      IsColoredBipartite r n p.1.1 p.2.1}
    ⟨fun p ↦ ⟨⟨p.1.1.1, p.1.2.1, p.2⟩, p.1.1.2, p.1.2.2⟩,
     fun B ↦ ⟨(⟨B.1.top, B.2.1⟩, ⟨B.1.bot, B.2.2⟩), B.1.valid⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end ColoredBipartite

/-- Anchored witness corresponding to Example 4.2: with $g = (1, 1, 1, 1)$
and $f = (2^2, 2^1, 3^1, 3)$, both `IsColoredBipartite` and $\gamma(f)^{-1}$-compatibility
hold. -/
theorem example_4_2_anchored_witness :
    let g : PartitionLen 4 := ⟨![1, 1, 1, 1], by decide⟩
    let f : ColoredSeq 3 4 :=
      ![⟨2, 2, by decide⟩, ⟨2, 1, by decide⟩, ⟨3, 1, by decide⟩, ⟨3, 0, by decide⟩]
    IsColoredBipartite 3 4 g f ∧
      g.IsCompatible (arLinearOrder 3 4) (toColoredPerm (arLinearOrder 3 4) f).symInv := by
  intro g f
  refine ⟨by decide, ?_⟩
  have hγ : toColoredPerm (arLinearOrder 3 4) f =
      ⟨mkPermFin ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide), ![2, 1, 1, 0]⟩ := by
    rw [toColoredPerm_eq_iff]
    refine ⟨fun k ↦ by fin_cases k <;> decide,
      fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide,
      fun a b hab hval ↦ by
        fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) | exact absurd hval (by decide) | decide⟩
  rw [hγ]; intro j hj; revert j hj; decide

/-! ### Lemma 4.3 and Theorem 4.4 -/

/-- Lemma 4.3(1): for any positive-dominant order $\mathcal{O}$ and any
colored sequence $f \in \mathbb{N}_0^{r, n}$, the sorted value partition
$\mu(f) = (f_{\pi(1)}, \dots, f_{\pi(n)})$ is $\gamma_{\mathcal{O}}(f)$-compatible. -/
theorem sortedPartition_isCompatible {r n : ℕ} [NeZero r]
    {O : LinearOrder (ColoredEntry r n)} (hO : IsPositiveDominant O) (f : ColoredSeq r n) :
    (f.sortedPartition O).IsCompatible O (toColoredPerm O f) := by
  intro j hj
  rcases n with _ | m
  · exact Fin.elim0 j
  · induction j using Fin.cases with
    | zero =>
      rw [hO.zero_mem_descentSet_iff, toColoredPerm_colorVec''] at hj
      exact ColoredNat.val_pos_of_color_pos hj
    | succ k =>
      rw [succ_mem_descentSet_iff] at hj
      change (f ((toColoredPerm O f).perm k.castSucc)).val <
        (f ((toColoredPerm O f).perm k.succ)).val
      exact lt_of_le_of_ne (monotone_val_toColoredPerm'' O f (Fin.castSucc_le_succ k)) fun heq ↦
        lt_asymm_of'' O hj (lt_entry_toColoredPerm_of_val_eq'' O f Fin.castSucc_lt_succ heq)

/-- Lemma 4.3(1) specialized to an anchored colored bipartite partition
$\left[\begin{smallmatrix} g \\ f \end{smallmatrix}\right] \in \mathfrak{B}(r, n)$ under the
Adin--Roichman ordering: $\mu(f)$ is $\gamma(f)$-compatible. -/
theorem IsColoredBipartite.isCompatible_toPartition {r n : ℕ} [NeZero r]
    {g : PartitionLen n} {f : ColoredSeq r n} (_hB : IsColoredBipartite r n g f) :
    (f.sortedPartition (arLinearOrder r n)).IsCompatible
      (arLinearOrder r n) (toColoredPerm (arLinearOrder r n) f) :=
  sortedPartition_isCompatible (isPositiveDominant_arLinearOrder r n) f

/-- Lemma 4.3(2): for $\left[\begin{smallmatrix} g \\ f \end{smallmatrix}
\right] \in \mathfrak{B}(r, n)$, $g$ is $\gamma(f)^{-1}$-compatible under the Adin--Roichman
ordering. -/
theorem IsColoredBipartite.isCompatible_symInv_top {r n : ℕ} [NeZero r]
    {g : PartitionLen n} {f : ColoredSeq r n} (hB : IsColoredBipartite r n g f) :
    g.IsCompatible (arLinearOrder r n) (toColoredPerm (arLinearOrder r n) f).symInv := by
  intro j hj
  rcases n with _ | m
  · exact Fin.elim0 j
  · set O := arLinearOrder r (m + 1)
    set hO := isPositiveDominant_arLinearOrder r (m + 1)
    set γ := toColoredPerm O f
    induction j using Fin.cases with
    | zero =>
      rw [hO.zero_mem_descentSet_iff, ColoredPerm.symInv_colorVec, toColoredPerm_colorVec''] at hj
      have h0 : γ.perm (γ.perm⁻¹ 0) = 0 := γ.perm.apply_symm_apply 0
      rw [h0] at hj; change 0 < g.parts 0
      exact Nat.pos_of_ne_zero fun hg0 ↦ hj.ne' (hB.2 (Nat.succ_pos m) hg0)
    | succ i =>
      rw [succ_mem_descentSet_iff] at hj
      change g.parts i.castSucc < g.parts i.succ
      rcases hB.1 ⟨i.val, by omega⟩ with hlt | ⟨_, hle⟩
      · exact hlt
      · exfalso
        have hcs : (⟨i.val, by omega⟩ : Fin (m + 1)) = i.castSucc := rfl
        have hsc : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = i.succ := rfl
        rw [hcs, hsc] at hle
        have hcu : γ.colorVec (γ.perm⁻¹ i.castSucc) = (f i.castSucc).color :=
          (toColoredPerm_colorVec'' O f _).trans
            (congrArg (fun k ↦ (f k).color) (γ.perm.apply_symm_apply i.castSucc))
        have hcv : γ.colorVec (γ.perm⁻¹ i.succ) = (f i.succ).color :=
          (toColoredPerm_colorVec'' O f _).trans
            (congrArg (fun k ↦ (f k).color) (γ.perm.apply_symm_apply i.succ))
        rw [arLinearOrder_lt_iff] at hj; rw [arColoredNatOrder_le_iff] at hle
        simp only [ColoredPerm.symInv_colorVec, ColoredPerm.entry_color, ColoredPerm.entry_val,
          ColoredPerm.symInv_perm, hcu, hcv] at hj
        have hcol_eq : (f i.castSucc).color = (f i.succ).color := by
          rcases hle with h1 | ⟨h1, _⟩ <;> rcases hj with h2 | ⟨h2, _⟩
          · omega
          · exact h2.symm
          · omega
          · exact h1
        have hval_le : (f i.castSucc).val ≤ (f i.succ).val := by
          rcases hle with h1 | ⟨_, h2⟩
          · exact absurd (congrArg Fin.val hcol_eq) (by omega)
          · exact h2
        rcases hj with h1 | ⟨_, h2⟩
        · exact absurd (congrArg Fin.val hcol_eq) (by omega)
        · have hpos_lt : γ.perm⁻¹ i.succ < γ.perm⁻¹ i.castSucc := Fin.succ_lt_succ_iff.mp h2
          have hu : γ.perm (γ.perm⁻¹ i.castSucc) = i.castSucc := γ.perm.apply_symm_apply i.castSucc
          have hv : γ.perm (γ.perm⁻¹ i.succ) = i.succ := γ.perm.apply_symm_apply i.succ
          rcases (toColoredPerm_lt_iff O f (γ.perm⁻¹ i.succ) (γ.perm⁻¹ i.castSucc)).mp hpos_lt
            with hval_lt | ⟨_, hent_lt⟩
          · change (f (γ.perm (γ.perm⁻¹ i.succ))).val < (f (γ.perm (γ.perm⁻¹ i.castSucc))).val
              at hval_lt
            rw [hv, hu] at hval_lt; omega
          · change O.lt (γ.entry (γ.perm⁻¹ i.succ)) (γ.entry (γ.perm⁻¹ i.castSucc)) at hent_lt
            rw [arLinearOrder_lt_iff] at hent_lt
            simp only [ColoredPerm.entry_color, ColoredPerm.entry_val, hv, hu] at hent_lt
            rcases hent_lt with h1 | ⟨_, hlt⟩
            · exact absurd (congrArg Fin.val hcol_eq) (by omega)
            · exact absurd (Fin.succ_lt_succ_iff.mp hlt) (not_lt.mpr Fin.castSucc_lt_succ.le)

/-- Acting on a $\gamma$-compatible partition $\mu$ recovers $\gamma$ under `toColoredPerm`. -/
theorem toColoredPerm_actColoredPerm {r n : ℕ} [NeZero r]
    {O : LinearOrder (ColoredEntry r n)} (hO : IsPositiveDominant O)
    (mu : PartitionLen n) (γ : ColoredPerm r n) (hmu : mu.IsCompatible O γ) :
    toColoredPerm O (mu.actColoredPerm hO γ hmu) = γ := by
  rw [toColoredPerm_eq_iff]
  refine ⟨fun k ↦ PartitionLen.actColoredPerm_perm_color hO mu γ hmu k,
    fun a b hab ↦ ?_, fun a b hab hval ↦ ?_⟩
  · simp only [PartitionLen.actColoredPerm_perm_val]; exact mu.monotone hab
  · simp only [PartitionLen.actColoredPerm_perm_val] at hval
    rcases n with _ | m
    · exact Fin.elim0 a
    · have hchain : ∀ d : ℕ, ∀ hd : a.val + d ≤ b.val,
          d = 0 ∨ O.lt (γ.entry a) (γ.entry ⟨a.val + d, by omega⟩) := by
        intro d; induction d with
        | zero => intro _; exact Or.inl rfl
        | succ d ih =>
          intro hd; right
          let c₁ : Fin (m + 1) := ⟨a.val + d, by omega⟩
          let c₂ : Fin m := ⟨a.val + d, by omega⟩
          have hlt_step : O.lt (γ.entry c₁) (γ.entry ⟨a.val + (d + 1), by omega⟩) := by
            by_contra hnotlt
            have hnotdes : c₂.succ ∉ descentSet O γ := fun hmem ↦ by
              have hlt := hmu c₂.succ hmem
              change mu.parts c₁ < mu.parts ⟨a.val + (d + 1), by omega⟩ at hlt
              have h1 := mu.monotone (show a ≤ c₁ from Fin.le_def.mpr (by simp [c₁]))
              have h2 := mu.monotone (show (⟨a.val + (d + 1), by omega⟩ : Fin (m + 1)) ≤ b from
                Fin.le_def.mpr (by omega))
              omega
            rw [succ_mem_descentSet_iff] at hnotdes
            rcases lt_trichotomy_of'' O (γ.entry c₁) (γ.entry ⟨a.val + (d + 1), by omega⟩) with
              h | heq | h
            · exact hnotlt h
            · exact absurd (γ.entry_injective heq) (Fin.ne_of_lt (by simp [c₁, Fin.lt_def]))
            · exact absurd h hnotdes
          rcases ih (by omega) with rfl | hprev
          · have ha_eq : c₁ = a := Fin.ext (by simp [c₁]); rwa [ha_eq] at hlt_step
          · exact lt_trans_of'' O hprev hlt_step
      rcases hchain (b.val - a.val) (by omega) with h0 | hlt
      · omega
      · have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b :=
          Fin.ext (Nat.add_sub_cancel' hab.le)
        rwa [hb_eq] at hlt

/-- Fiber bijection between $\gamma$-compatible partitions and sequences $f$ with
$\gamma_{\mathcal{O}}(f) = \gamma$, constructed via `PartitionLen.actColoredPerm` and
`ColoredSeq.sortedPartition`. -/
def compatiblePartitionEquivFiber {r n : ℕ} [NeZero r]
    (O : LinearOrder (ColoredEntry r n)) (hO : IsPositiveDominant O) (γ : ColoredPerm r n) :
    {mu : PartitionLen n // mu.IsCompatible O γ} ≃
      {f : ColoredSeq r n // toColoredPerm O f = γ} where
  toFun mu := ⟨mu.1.actColoredPerm hO γ mu.2, toColoredPerm_actColoredPerm hO mu.1 γ mu.2⟩
  invFun f :=
    ⟨f.1.sortedPartition O, by rcases f with ⟨f, rfl⟩; exact sortedPartition_isCompatible hO f⟩
  left_inv mu := by
    ext k; simp only [ColoredSeq.sortedPartition_parts]
    have hperm : (toColoredPerm O (mu.1.actColoredPerm hO γ mu.2)).perm = γ.perm :=
      congrArg ColoredPerm.perm (toColoredPerm_actColoredPerm hO mu.1 γ mu.2)
    rw [hperm, PartitionLen.actColoredPerm_perm_val]
  right_inv f := by
    rcases f with ⟨f, rfl⟩
    have hperm : ∀ i : Fin n,
        (toColoredPerm O f).perm ((toColoredPerm O f).perm.symm i) = i :=
      fun i ↦ (toColoredPerm O f).perm.apply_symm_apply i
    have hact : ∀ i : Fin n,
        (f.sortedPartition O).actColoredPerm hO (toColoredPerm O f)
          (sortedPartition_isCompatible hO f)
          ((toColoredPerm O f).perm ((toColoredPerm O f).perm.symm i)) =
        (f.sortedPartition O).actColoredPerm hO (toColoredPerm O f)
          (sortedPartition_isCompatible hO f) i := fun i ↦ by rw [hperm i]
    ext i
    · rw [← congrArg (fun x ↦ x.val) (hact i), PartitionLen.actColoredPerm_perm_val,
        ColoredSeq.sortedPartition_parts, hperm i]
    · rw [← congrArg (fun x ↦ x.color) (hact i), PartitionLen.actColoredPerm_perm_color,
        toColoredPerm_colorVec'', hperm i]

@[simp]
theorem maxVal_compatiblePartitionEquivFiber {r n : ℕ} [NeZero r]
    (O : LinearOrder (ColoredEntry r n)) (hO : IsPositiveDominant O) (γ : ColoredPerm r n)
    (mu : {mu : PartitionLen n // mu.IsCompatible O γ}) :
    (compatiblePartitionEquivFiber O hO γ mu).1.maxVal = mu.1.maxVal := by
  rw [← congrArg (fun x ↦ x.1.maxVal) ((compatiblePartitionEquivFiber O hO γ).left_inv mu)]
  rcases n with _ | m
  · rfl
  · rw [maxVal_eq_val_last O, PartitionLen.maxVal_eq_parts_last]; rfl

@[simp]
theorem weight_compatiblePartitionEquivFiber {r n : ℕ} [NeZero r]
    (O : LinearOrder (ColoredEntry r n)) (hO : IsPositiveDominant O) (γ : ColoredPerm r n)
    (mu : {mu : PartitionLen n // mu.IsCompatible O γ}) :
    (compatiblePartitionEquivFiber O hO γ mu).1.weight = mu.1.weight := by
  rw [← congrArg (fun x ↦ x.1.weight) ((compatiblePartitionEquivFiber O hO γ).left_inv mu),
    ColoredSeq.weight_def, PartitionLen.weight_def,
    ← Equiv.sum_comp (toColoredPerm O (compatiblePartitionEquivFiber O hO γ mu).1).perm]
  rfl

/-- Theorem 4.4: bijection between anchored colored bipartite
partitions $\mathfrak{B}(r, n)$ and compatible triples $(\gamma, \lambda, \mu)$ where
$\gamma \in \mathfrak{G}(r, n)$, $\mu \in \mathscr{P}_n$ is $\gamma$-compatible, and
$\lambda \in \mathscr{P}_n$ is $\gamma^{-1}$-compatible under the Adin--Roichman ordering. -/
def secondBijection {r n : ℕ} [NeZero r] :
    ColoredBipartite r n ≃
      {t : ColoredPerm r n × PartitionLen n × PartitionLen n //
        t.2.2.IsCompatible (arLinearOrder r n) t.1 ∧
          t.2.1.IsCompatible (arLinearOrder r n) t.1.symInv} where
  toFun B :=
    ⟨(toColoredPerm (arLinearOrder r n) B.bot, B.top,
        B.bot.sortedPartition (arLinearOrder r n)),
      B.valid.isCompatible_toPartition, B.valid.isCompatible_symInv_top⟩
  invFun t :=
    let O := arLinearOrder r n; let hO := isPositiveDominant_arLinearOrder r n
    let γ := t.1.1; let lam := t.1.2.1; let mu := t.1.2.2
    let f : ColoredSeq r n := mu.actColoredPerm hO γ t.2.1
    { top := lam, bot := f
      valid := by
        refine ⟨fun i ↦ ?_, fun hn hlam0 ↦ ?_⟩
        · rcases n with _ | m
          · exact Fin.elim0 i
          · let j : Fin m := ⟨i.val, by omega⟩
            change lam.parts j.castSucc < lam.parts j.succ ∨
              (lam.parts j.castSucc = lam.parts j.succ ∧
                (arColoredNatOrder r).le (f j.castSucc) (f j.succ))
            rcases lt_or_eq_of_le (lam.monotone (Fin.castSucc_le_succ j)) with hlt | heq
            · exact Or.inl hlt
            · refine Or.inr ⟨heq, ?_⟩
              have hnotdes : j.succ ∉ descentSet O γ.symInv := fun hmem ↦ by
                have hlt := t.2.2 j.succ hmem
                change lam.parts j.castSucc < lam.parts j.succ at hlt; omega
              rw [succ_mem_descentSet_iff] at hnotdes
              have hu : γ.perm (γ.perm⁻¹ j.castSucc) = j.castSucc := γ.perm.apply_symm_apply _
              have hv : γ.perm (γ.perm⁻¹ j.succ) = j.succ := γ.perm.apply_symm_apply _
              have hfu : f j.castSucc = f (γ.perm (γ.perm⁻¹ j.castSucc)) := by rw [hu]
              have hfv : f j.succ = f (γ.perm (γ.perm⁻¹ j.succ)) := by rw [hv]
              have hle_inv : O.le (γ.symInv.entry j.castSucc) (γ.symInv.entry j.succ) := by
                rcases lt_trichotomy_of'' O (γ.symInv.entry j.castSucc) (γ.symInv.entry j.succ)
                  with h | heq' | h
                · exact le_of_lt h
                · exact le_of_eq heq'
                · exact absurd h hnotdes
              rw [arLinearOrder_le_iff] at hle_inv; rw [arColoredNatOrder_le_iff]
              simpa only [f, hfu, hfv, PartitionLen.actColoredPerm_perm_val,
                PartitionLen.actColoredPerm_perm_color, ColoredPerm.entry_symInv,
                ColoredEntry.posEntry_val, ColoredEntry.posEntry_color]
                using hle_inv.imp id
                  (fun ⟨hc, huv⟩ ↦ ⟨hc, mu.monotone (Fin.succ_le_succ_iff.mp huv)⟩)
        · rcases n with _ | m
          · exact absurd hn (Nat.not_lt_zero 0)
          · change lam.parts 0 = 0 at hlam0; change (f 0).color.val = 0
            have hnotdes : (0 : Fin (m + 1)) ∉ descentSet O γ.symInv := fun hmem ↦ by
              have hlt := t.2.2 0 hmem; change 0 < lam.parts 0 at hlt; omega
            rw [hO.zero_mem_descentSet_iff] at hnotdes
            have hf0 : f 0 = f (γ.perm (γ.perm⁻¹ 0)) := by simp
            rw [hf0]
            simp only [f, PartitionLen.actColoredPerm_perm_color, ColoredPerm.symInv_colorVec]
              at hnotdes ⊢
            omega }
  left_inv B := by
    have hR := (compatiblePartitionEquivFiber (arLinearOrder r n)
      (isPositiveDominant_arLinearOrder r n) (toColoredPerm (arLinearOrder r n) B.bot)).right_inv
      ⟨B.bot, rfl⟩
    ext i
    · rfl
    · exact congrArg (fun x ↦ (x.1 i).val) hR
    · exact congrArg (fun x ↦ (x.1 i).color.val) hR
  right_inv t := by
    have hL := (compatiblePartitionEquivFiber (arLinearOrder r n)
      (isPositiveDominant_arLinearOrder r n) t.1.1).left_inv ⟨t.1.2.2, t.2.1⟩
    have hγ :=
      toColoredPerm_actColoredPerm (isPositiveDominant_arLinearOrder r n) t.1.2.2 t.1.1 t.2.1
    exact Subtype.ext (Prod.ext hγ (Prod.ext rfl (congrArg Subtype.val hL)))

@[simp]
theorem secondBijection_top {r n : ℕ} [NeZero r] (B : ColoredBipartite r n) :
    (secondBijection B).1.2.1 = B.top := rfl

@[simp]
theorem secondBijection_sortedPartition {r n : ℕ} [NeZero r] (B : ColoredBipartite r n) :
    (secondBijection B).1.2.2 = B.bot.sortedPartition (arLinearOrder r n) := rfl

theorem secondBijection_maxVal_bot {r n : ℕ} [NeZero r] (B : ColoredBipartite r n) :
    B.bot.maxVal = (secondBijection B).1.2.2.maxVal := by
  rcases n with _ | m
  · rfl
  · rw [maxVal_eq_val_last (arLinearOrder r (m + 1)), PartitionLen.maxVal_eq_parts_last]; rfl

theorem secondBijection_weight_bot {r n : ℕ} [NeZero r] (B : ColoredBipartite r n) :
    B.bot.weight = (secondBijection B).1.2.2.weight := by
  rw [ColoredSeq.weight_def, PartitionLen.weight_def,
    ← Equiv.sum_comp (toColoredPerm (arLinearOrder r n) B.bot).perm]
  rfl

theorem secondBijection_colWeight_bot {r n : ℕ} [NeZero r] (B : ColoredBipartite r n) :
    B.bot.colWeight = (secondBijection B).1.1.colWeight :=
  (colWeight_toColoredPerm (arLinearOrder r n) B.bot).symm

/-! ### Bounded column-multiset generating identity for $\mathfrak{B}(k_1, k_2)$ -/

/-- A valid colored column $\binom{i}{j^m}$ appearing in $\mathfrak{B}(k_1, k_2)$:
$0 \le i \le k_1$, $0 \le j \le k_2$, $0 \le m < r$, $j = 0 \implies m = 0$, and
$i = 0 \implies m = 0$. -/
@[ext]
structure BipartiteCol (r k₁ k₂ : ℕ) where
  /-- Top entry $i \in \{0, \dots, k_1\}$. -/
  top : Fin (k₁ + 1)
  /-- Bottom base value $j \in \{0, \dots, k_2\}$. -/
  botVal : Fin (k₂ + 1)
  /-- Bottom color $m \in \{0, \dots, r - 1\}$. -/
  botColor : Fin r
  /-- Normalization condition $j = 0 \implies m = 0$. -/
  color_eq_zero_of_botVal_eq_zero : botVal.val = 0 → botColor.val = 0
  /-- Anchor condition $i = 0 \implies m = 0$. -/
  color_eq_zero_of_top_eq_zero : top.val = 0 → botColor.val = 0
  deriving DecidableEq

namespace BipartiteCol

/-- Canonical embedding of `BipartiteCol r k₁ k₂` into bounded triples. -/
def equivSubtype (r k₁ k₂ : ℕ) :
    BipartiteCol r k₁ k₂ ≃
      {p : Fin (k₁ + 1) × Fin (k₂ + 1) × Fin r //
        (p.2.1.val = 0 → p.2.2.val = 0) ∧ (p.1.val = 0 → p.2.2.val = 0)} :=
  ⟨fun c ↦ ⟨(c.top, c.botVal, c.botColor),
      c.color_eq_zero_of_botVal_eq_zero, c.color_eq_zero_of_top_eq_zero⟩,
    fun p ↦ ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintype (r k₁ k₂ : ℕ) : Fintype (BipartiteCol r k₁ k₂) :=
  Fintype.ofEquiv _ (equivSubtype r k₁ k₂).symm

/-- Underlying colored integer $j^m \in \mathbb{N}_0^r$ of a column. -/
def toColoredNat {r k₁ k₂ : ℕ} (c : BipartiteCol r k₁ k₂) : ColoredNat r :=
  ⟨c.botVal.val, c.botColor, c.color_eq_zero_of_botVal_eq_zero⟩

/-- Lexicographic column order: increasing in `top`, then in `toColoredNat` under
`arColoredNatOrder r`. -/
@[instance_reducible]
def colOrder (r k₁ k₂ : ℕ) : LinearOrder (BipartiteCol r k₁ k₂) :=
  let _ : LinearOrder (ColoredNat r) := arColoredNatOrder r
  LinearOrder.lift' (fun c : BipartiteCol r k₁ k₂ ↦ toLex (c.top.val, c.toColoredNat)) <| by
    intro c₁ c₂ h
    have hp := Prod.ext_iff.mp (congrArg ofLex h)
    ext
    · exact hp.1
    · exact congrArg ColoredNat.val hp.2
    · exact congrArg (fun z : ColoredNat r ↦ z.color.val) hp.2

theorem colOrder_le_iff {r k₁ k₂ : ℕ} (c₁ c₂ : BipartiteCol r k₁ k₂) :
    (colOrder r k₁ k₂).le c₁ c₂ ↔
      c₁.top.val < c₂.top.val ∨
        (c₁.top.val = c₂.top.val ∧ (arColoredNatOrder r).le c₁.toColoredNat c₂.toColoredNat) := by
  let _ : LinearOrder (ColoredNat r) := arColoredNatOrder r
  change toLex (c₁.top.val, c₁.toColoredNat) ≤ toLex (c₂.top.val, c₂.toColoredNat) ↔ _
  rw [Prod.Lex.toLex_le_toLex]

end BipartiteCol

private lemma card_le_lt_of_monotone {n : ℕ} {α : Type*} [DecidableEq α] (O : LinearOrder α)
    {f₁ f₂ : Fin n → α} (hf₁ : ∀ a b : Fin n, a ≤ b → O.le (f₁ a) (f₁ b))
    (hf₂ : ∀ a b : Fin n, a ≤ b → O.le (f₂ a) (f₂ b))
    (hcard : ∀ c : α, (Finset.univ.filter fun t : Fin n ↦ f₁ t = c).card =
      (Finset.univ.filter fun t : Fin n ↦ f₂ t = c).card)
    (t₀ : Fin n) (hlt : O.lt (f₁ t₀) (f₂ t₀)) : False := by
  let _ : LinearOrder α := O
  have hle_card : (Finset.univ.filter fun t : Fin n ↦ f₁ t ≤ f₁ t₀).card =
      (Finset.univ.filter fun t : Fin n ↦ f₂ t ≤ f₁ t₀).card := by
    let D := (Finset.univ.image f₁ ∪ Finset.univ.image f₂).filter (fun d : α ↦ d ≤ f₁ t₀)
    have hsplit : ∀ f : Fin n → α, (∀ t, f t ∈ Finset.univ.image f₁ ∪ Finset.univ.image f₂) →
        (Finset.univ.filter fun t : Fin n ↦ f t ≤ f₁ t₀).card =
          ∑ d ∈ D, (Finset.univ.filter fun t : Fin n ↦ f t = d).card := fun f hf ↦ by
      rw [← Finset.card_biUnion]
      · congr 1; ext t; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion]
        exact ⟨fun ht ↦ ⟨f t, ⟨hf t, ht⟩, rfl⟩, fun ⟨_, ⟨_, hd⟩, hfd⟩ ↦ hfd ▸ hd⟩
      · intro d₁ _ d₂ _ hd; exact Finset.disjoint_filter.mpr fun t _ h1 h2 ↦ hd (h1.symm.trans h2)
    rw [hsplit f₁ fun t ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)),
      hsplit f₂ fun t ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))]
    exact Finset.sum_congr rfl fun d _ ↦ hcard d
  have h1_ge : t₀.val + 1 ≤ (Finset.univ.filter fun t : Fin n ↦ f₁ t ≤ f₁ t₀).card := by
    have hsub := Finset.card_le_card (s := Finset.univ.filter fun t : Fin n ↦ t ≤ t₀)
      (t := Finset.univ.filter fun t : Fin n ↦ f₁ t ≤ f₁ t₀) fun t ht ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₁ t t₀ (Finset.mem_filter.mp ht).2⟩
    have himg : (Finset.univ.filter fun t : Fin n ↦ t ≤ t₀).image Fin.val =
        Finset.range (t₀.val + 1) := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨_, ht, hx⟩ ↦ hx ▸ Nat.lt_succ_of_le ht,
        fun hx ↦ ⟨⟨x, by omega⟩, Nat.le_of_lt_succ hx, rfl⟩⟩
    rwa [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range] at hsub
  have h2_le : (Finset.univ.filter fun t : Fin n ↦ f₂ t ≤ f₁ t₀).card ≤ t₀.val := by
    have hsub := Finset.card_le_card (s := Finset.univ.filter fun t : Fin n ↦ f₂ t ≤ f₁ t₀)
      (t := Finset.univ.filter fun t : Fin n ↦ t < t₀) fun t ht ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; rw [not_lt] at hge
        exact not_lt.mpr ((hf₂ t₀ t hge).trans (Finset.mem_filter.mp ht).2) hlt
    have himg : (Finset.univ.filter fun t : Fin n ↦ t < t₀).image Fin.val =
        Finset.range t₀.val := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨_, ht, hx⟩ ↦ hx ▸ ht, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
    rwa [← Finset.card_image_of_injective (Finset.univ.filter fun t : Fin n ↦ t < t₀)
      Fin.val_injective, himg, Finset.card_range] at hsub
  omega

private lemma monotone_eq_of_card_fiber_eq {n : ℕ} {α : Type*} [DecidableEq α] (O : LinearOrder α)
    {f₁ f₂ : Fin n → α} (hf₁ : ∀ a b : Fin n, a ≤ b → O.le (f₁ a) (f₁ b))
    (hf₂ : ∀ a b : Fin n, a ≤ b → O.le (f₂ a) (f₂ b))
    (hcard : ∀ c : α, (Finset.univ.filter fun t : Fin n ↦ f₁ t = c).card =
      (Finset.univ.filter fun t : Fin n ↦ f₂ t = c).card) :
    f₁ = f₂ := by
  by_contra hne
  have hex : ∃ k : ℕ, ∃ hk : k < n, f₁ ⟨k, hk⟩ ≠ f₂ ⟨k, hk⟩ := by
    by_contra hall; exact hne (funext fun t ↦ by push Not at hall; exact hall t.val t.isLt)
  obtain ⟨hk₀, hne₀⟩ := Nat.find_spec hex
  let t₀ : Fin n := ⟨Nat.find hex, hk₀⟩
  rcases lt_trichotomy_of'' O (f₁ t₀) (f₂ t₀) with h12 | heq | h21
  · exact card_le_lt_of_monotone O hf₁ hf₂ hcard t₀ h12
  · exact absurd heq hne₀
  · exact card_le_lt_of_monotone O hf₂ hf₁ (fun c ↦ (hcard c).symm) t₀ h21

/-- Canonical monotone sequence `Fin n → Fin m` realizing a given multiplicity vector `κ`. -/
def finMonotoneOfMultiplicity : ∀ (m n : ℕ) (κ : Fin m → ℕ),
    ∑ c : Fin m, κ c = n →
      {seq : Fin n → Fin m // Monotone seq ∧
        ∀ c : Fin m, (Finset.univ.filter fun t : Fin n ↦ seq t = c).card = κ c}
  | 0, n, _, hsum => by
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum; subst hsum
    exact ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun c ↦ Fin.elim0 c⟩
  | m + 1, n, κ, hsum => by
    rw [Fin.sum_univ_succ] at hsum
    obtain ⟨seq', hmono', hcard'⟩ := finMonotoneOfMultiplicity m (n - κ 0) (fun d ↦ κ d.succ)
      (by omega)
    refine ⟨fun t : Fin n ↦ if h : t.val < κ 0 then 0 else (seq' ⟨t.val - κ 0, by omega⟩).succ,
      ?_, ?_⟩
    · intro a b hab; dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.zero_le _
      · omega
      · exact Fin.succ_le_succ_iff.mpr (hmono' (Nat.sub_le_sub_right hab (κ 0)))
    · intro c; induction c using Fin.cases with
      | zero =>
        have hfilt : (Finset.univ.filter fun t : Fin n ↦
            (if h : t.val < κ 0 then (0 : Fin (m + 1)) else
              (seq' ⟨t.val - κ 0, by omega⟩).succ) = 0) =
            Finset.univ.filter fun t : Fin n ↦ t.val < κ 0 := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with ht <;> simp [ht, Fin.succ_ne_zero]
        have himg : (Finset.univ.filter fun t : Fin n ↦ t.val < κ 0).image Fin.val =
            Finset.range (κ 0) := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          exact ⟨fun ⟨_, ht, hx⟩ ↦ hx ▸ ht, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
        rw [hfilt, ← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
      | succ d =>
        rw [← hcard' d]
        refine Finset.card_bij
          (fun t ht ↦ ⟨t.val - κ 0, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            split_ifs at ht with h0
            · exact absurd ht (Fin.succ_ne_zero _).symm
            · omega⟩) ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          split_ifs at ht with h0
          · exact absurd ht (Fin.succ_ne_zero _).symm
          · exact Fin.succ_inj.mp ht
        · intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          have h1 : ¬ t₁.val < κ 0 := fun h0 ↦ by
            simp only [h0, ↓reduceDIte] at ht₁; exact Fin.succ_ne_zero _ ht₁.symm
          have h2 : ¬ t₂.val < κ 0 := fun h0 ↦ by
            simp only [h0, ↓reduceDIte] at ht₂; exact Fin.succ_ne_zero _ ht₂.symm
          have hval : t₁.val - κ 0 = t₂.val - κ 0 := congrArg Fin.val heq
          ext; omega
        · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          let t₀ : Fin n := ⟨κ 0 + u.val, by omega⟩
          have hnot : ¬ t₀.val < κ 0 := by simp [t₀]
          have hsub : (⟨t₀.val - κ 0, by omega⟩ : Fin (n - κ 0)) = u := by ext; simp [t₀]
          refine ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hsub⟩
          simp only [hnot, ↓reduceDIte, hsub, hu]

/-- Order isomorphism between `Fin (Fintype.card (BipartiteCol r k₁ k₂))` and
`BipartiteCol r k₁ k₂` under `BipartiteCol.colOrder`. -/
noncomputable def colOrderIsoFin (r k₁ k₂ : ℕ) :
    @OrderIso (Fin (Fintype.card (BipartiteCol r k₁ k₂))) (BipartiteCol r k₁ k₂)
      inferInstance (BipartiteCol.colOrder r k₁ k₂).toLE :=
  let ι := BipartiteCol r k₁ k₂
  let _ : LinearOrder ι := BipartiteCol.colOrder r k₁ k₂
  let iso := Finset.univ.orderIsoOfFin (Finset.card_univ (α := ι))
  let eIso : Fin (Fintype.card ι) ≃ ↥(Finset.univ : Finset ι) := iso.toEquiv
  let eSet : ↥(Finset.univ : Finset ι) ≃ ι :=
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  { toEquiv := eIso.trans eSet, map_rel_iff' := iso.map_rel_iff }

attribute [local irreducible] colOrderIsoFin

/-- Column-multiset bijection between bounded colored bipartite partitions
$\mathfrak{B}(k_1, k_2)$ and multiplicity functions on `BipartiteCol r k₁ k₂` summing to $n$. -/
noncomputable def boundedBipartiteEquivMultiplicity (r n k₁ k₂ : ℕ) :
    {B : ColoredBipartite r n // B.top.maxVal ≤ k₁ ∧ B.bot.maxVal ≤ k₂} ≃
      {κ : BipartiteCol r k₁ k₂ → ℕ // ∑ c : BipartiteCol r k₁ k₂, κ c = n} where
  toFun B :=
    let col : Fin n → BipartiteCol r k₁ k₂ := fun t ↦
      { top := ⟨B.1.top.parts t, Nat.lt_succ_of_le (PartitionLen.maxVal_le_iff.mp B.2.1 t)⟩
        botVal := ⟨(B.1.bot t).val, Nat.lt_succ_of_le (ColoredSeq.maxVal_le_iff.mp B.2.2 t)⟩
        botColor := (B.1.bot t).color
        color_eq_zero_of_botVal_eq_zero := (B.1.bot t).color_eq_zero_of_val_eq_zero
        color_eq_zero_of_top_eq_zero := B.1.valid.color_eq_zero_of_top_eq_zero t }
    ⟨fun c ↦ (Finset.univ.filter fun t : Fin n ↦ col t = c).card, by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := col) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm⟩
  invFun κ :=
    let ι := BipartiteCol r k₁ k₂
    let _ : LinearOrder ι := BipartiteCol.colOrder r k₁ k₂
    let e := colOrderIsoFin r k₁ k₂
    let seq' := finMonotoneOfMultiplicity (Fintype.card ι) n (fun d ↦ κ.1 (e d))
      ((Equiv.sum_comp e.toEquiv κ.1).trans κ.2)
    let col : Fin n → ι := fun t ↦ e (seq'.1 t)
    ⟨{ top := ⟨fun t ↦ (col t).top.val, fun a b hab ↦ by
         have hle := (BipartiteCol.colOrder_le_iff (col a) (col b)).mp (e.monotone (seq'.2.1 hab))
         rcases hle with hlt | ⟨heq, _⟩
         · exact hlt.le
         · exact heq.le⟩
       bot := fun t ↦ (col t).toColoredNat
       valid := ⟨fun i ↦ (BipartiteCol.colOrder_le_iff _ _).mp
         (e.monotone (seq'.2.1 (Fin.le_def.mpr (Nat.le_succ i.val)))),
         fun hn h0 ↦ (col ⟨0, hn⟩).color_eq_zero_of_top_eq_zero h0⟩ },
      PartitionLen.maxVal_le_iff.mpr fun t ↦ Nat.lt_succ_iff.mp (col t).top.isLt,
      ColoredSeq.maxVal_le_iff.mpr fun t ↦ Nat.lt_succ_iff.mp (col t).botVal.isLt⟩
  left_inv B := by
    let ι := BipartiteCol r k₁ k₂
    let O : LinearOrder ι := BipartiteCol.colOrder r k₁ k₂
    let colB : Fin n → ι := fun t ↦
      { top := ⟨B.1.top.parts t, Nat.lt_succ_of_le (PartitionLen.maxVal_le_iff.mp B.2.1 t)⟩
        botVal := ⟨(B.1.bot t).val, Nat.lt_succ_of_le (ColoredSeq.maxVal_le_iff.mp B.2.2 t)⟩
        botColor := (B.1.bot t).color
        color_eq_zero_of_botVal_eq_zero := (B.1.bot t).color_eq_zero_of_val_eq_zero
        color_eq_zero_of_top_eq_zero := B.1.valid.color_eq_zero_of_top_eq_zero t }
    have hmonoB : ∀ a b : Fin n, a ≤ b → O.le (colB a) (colB b) := by
      rcases n with _ | m
      · intro a; exact Fin.elim0 a
      · intro a b hab; revert b; intro b hab
        induction hd : b.val - a.val generalizing b with
        | zero =>
          have hab_eq : a = b := Fin.ext (by omega)
          subst hab_eq; exact @le_refl _ O.toPreorder _
        | succ d ih =>
          have hab' : a.val ≤ b.val := hab
          let prev : Fin (m + 1) := ⟨a.val + d, by omega⟩
          have hprev_le := ih prev (by change a.val ≤ a.val + d; omega) (by simp [prev])
          have hstep_raw := B.1.valid.1 ⟨a.val + d, by omega⟩
          have hstep : O.le (colB prev) (colB b) := by
            rw [BipartiteCol.colOrder_le_iff]
            have hprev_eq : (⟨a.val + d, by omega⟩ : Fin (m + 1)) = prev := rfl
            have hb_eq : (⟨a.val + d + 1, by omega⟩ : Fin (m + 1)) = b :=
              Fin.ext (by simp only; omega)
            rw [hprev_eq, hb_eq] at hstep_raw; exact hstep_raw
          exact @le_trans _ O.toPreorder _ _ _ hprev_le hstep
    let e := colOrderIsoFin r k₁ k₂
    let κ : ι → ℕ := fun c ↦ (Finset.univ.filter fun t : Fin n ↦ colB t = c).card
    have hsum_κ : ∑ c : ι, κ c = n := by
      simpa [κ] using (Finset.card_eq_sum_card_fiberwise (f := colB) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    let seq' := finMonotoneOfMultiplicity (Fintype.card ι) n (fun d ↦ κ (e d))
      ((Equiv.sum_comp e.toEquiv κ).trans hsum_κ)
    have hcard_eq : ∀ c : BipartiteCol r k₁ k₂,
        (Finset.univ.filter fun t : Fin n ↦ e (seq'.1 t) = c).card =
          (Finset.univ.filter fun t : Fin n ↦ colB t = c).card := fun c ↦ by
      have hfilt : (Finset.univ.filter fun t : Fin n ↦ e (seq'.1 t) = c) =
          Finset.univ.filter fun t : Fin n ↦ seq'.1 t = e.symm c := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h ▸ (e.symm_apply_apply _).symm, fun h ↦ h ▸ e.apply_symm_apply _⟩
      rw [hfilt, seq'.2.2 (e.symm c), e.apply_symm_apply]
    have hcol_eq := monotone_eq_of_card_fiber_eq (BipartiteCol.colOrder r k₁ k₂)
      (fun a b hab ↦ e.monotone (seq'.2.1 hab)) hmonoB hcard_eq
    apply Subtype.ext; ext t <;> dsimp only
    · exact congrArg (fun c : ι ↦ c.top.val) (congrFun hcol_eq t)
    · exact congrArg (fun c : ι ↦ c.botVal.val) (congrFun hcol_eq t)
    · exact congrArg (fun c : ι ↦ c.botColor.val) (congrFun hcol_eq t)
  right_inv κ := by
    let ι := BipartiteCol r k₁ k₂; let _ : LinearOrder ι := BipartiteCol.colOrder r k₁ k₂
    let e := colOrderIsoFin r k₁ k₂
    let seq' := finMonotoneOfMultiplicity (Fintype.card ι) n (fun d ↦ κ.1 (e d))
      ((Equiv.sum_comp e.toEquiv κ.1).trans κ.2)
    ext c
    have hfilt : (Finset.univ.filter fun t : Fin n ↦ e (seq'.1 t) = c) =
        Finset.univ.filter fun t : Fin n ↦ seq'.1 t = e.symm c := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h ▸ (e.symm_apply_apply _).symm, fun h ↦ h ▸ e.apply_symm_apply _⟩
    change (Finset.univ.filter fun t : Fin n ↦ e (seq'.1 t) = c).card = κ.1 c
    rw [hfilt, seq'.2.2 (e.symm c), e.apply_symm_apply]

theorem weights_boundedBipartiteEquivMultiplicity {r n k₁ k₂ : ℕ}
    (B : {B : ColoredBipartite r n // B.top.maxVal ≤ k₁ ∧ B.bot.maxVal ≤ k₂}) :
    let κ := (boundedBipartiteEquivMultiplicity r n k₁ k₂ B).1
    B.1.top.weight = ∑ c : BipartiteCol r k₁ k₂, κ c * c.top.val ∧
      B.1.bot.weight = ∑ c : BipartiteCol r k₁ k₂, κ c * c.botVal.val ∧
      B.1.bot.colWeight = ∑ c : BipartiteCol r k₁ k₂, κ c * c.botColor.val := by
  intro κ
  let col : Fin n → BipartiteCol r k₁ k₂ := fun t ↦
    { top := ⟨B.1.top.parts t, Nat.lt_succ_of_le (PartitionLen.maxVal_le_iff.mp B.2.1 t)⟩
      botVal := ⟨(B.1.bot t).val, Nat.lt_succ_of_le (ColoredSeq.maxVal_le_iff.mp B.2.2 t)⟩
      botColor := (B.1.bot t).color
      color_eq_zero_of_botVal_eq_zero := (B.1.bot t).color_eq_zero_of_val_eq_zero
      color_eq_zero_of_top_eq_zero := B.1.valid.color_eq_zero_of_top_eq_zero t }
  have hproj : ∀ (g : BipartiteCol r k₁ k₂ → ℕ) (f : Fin n → ℕ), (∀ t, f t = g (col t)) →
      ∑ t : Fin n, f t = ∑ c : BipartiteCol r k₁ k₂, κ c * g c := fun g f hf ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := col) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hinner : ∑ t ∈ Finset.univ.filter (fun x : Fin n ↦ col x = c), f t =
        ∑ _ ∈ Finset.univ.filter (fun x : Fin n ↦ col x = c), g c :=
      Finset.sum_congr rfl fun t ht ↦ (hf t).trans (congrArg g (Finset.mem_filter.mp ht).2)
    rw [hinner, Finset.sum_const, smul_eq_mul]; rfl
  exact ⟨hproj (fun c ↦ c.top.val) B.1.top.parts fun _ ↦ rfl,
    hproj (fun c ↦ c.botVal.val) (fun t ↦ (B.1.bot t).val) fun _ ↦ rfl,
    hproj (fun c ↦ c.botColor.val) (fun t ↦ (B.1.bot t).color.val) fun _ ↦ rfl⟩

end Papers.arxiv_2408_13941
