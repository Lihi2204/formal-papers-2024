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

public import Papers.arxiv_2408_13941.ColoredPerm
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Colored Sequences, the First Garsia--Gessel Bijection, and Fiber Generating Series

This module formalizes Section 3 (Definitions 3.1, 3.2, 3.4, 3.7, Proposition 3.6, Lemma 3.8,
Lemma 3.10, and Examples 3.3, 3.5, 3.9) of Tingyao Xiong's paper on wreath product identities
under standard Lean axioms: colored integer sequences `ColoredSeq r n` ($\mathbb{N}_0^{r,n}$),
the canonical sorted colored permutation `toColoredPerm O f` ($\gamma_{\mathcal{O}}(f)$), partitions
of length $n$ `PartitionLen n` ($\mathscr{P}_n$) with $\gamma$-compatibility `IsCompatible` and
action `actColoredPerm` ($\lambda^\gamma$), the first bijection `firstBijection` onto
$\mathfrak{G}(r, n) \times \mathscr{P}_n$ for any positive-dominant ordering $\mathcal{O}$, and
the bivariate fiber generating series identity `fiberSeries_mul_prod_one_sub` in
`MvPowerSeries (Fin 2) R`.

## Main declarations

* `ColoredSeq`, `ColoredSeq.maxVal`, `ColoredSeq.weight`, `ColoredSeq.colWeight`,
  `ColoredSeq.weight_le_mul_maxVal`.
* `toColoredPerm`, `toColoredPerm_eq_iff`, `monotone_val_toColoredPerm`,
  `lt_entry_toColoredPerm_of_val_eq`, `colWeight_toColoredPerm`, `toColoredPerm_ar_bz_witness`.
* `PartitionLen`, `PartitionLen.maxVal`, `PartitionLen.weight`, `PartitionLen.extParts`,
  `PartitionLen.IsCompatible`, `PartitionLen.actColoredPerm`, `ColoredSeq.sortedPartition`.
* `descentPrefixCount`, `sum_descentPrefixCount_eq`, `ColoredSeq.toPartition`,
  `firstBijection`, `maxVal_firstBijection`, `weight_firstBijection`, `firstBijection_witness`.
* `partitionGenSeries`, `partitionGenSeries_mul_prod_one_sub`, `fiberSeries`,
  `fiberSeries_mul_prod_one_sub`, `fiberSeries_eq_mul_inv`.

## Source correspondence

- `main.tex` (Section 3, lines 329--464):
  - `\label{sequence of non-ne}`: `ColoredSeq`, `ColoredSeq.maxVal`, `ColoredSeq.weight`,
    `ColoredSeq.colWeight`, `ColoredSeq.weight_le_mul_maxVal`.
  - `\label{colored permutation}`: `toColoredPerm`, `toColoredPerm_eq_iff`,
    `monotone_val_toColoredPerm`, `lt_entry_toColoredPerm_of_val_eq`, `colWeight_toColoredPerm`.
  - `\label{permutation under different color}`: `witnessSeqFin6`, `toColoredPerm_ar_bz_witness`.
  - `\label{partition}`: `PartitionLen`, `PartitionLen.maxVal`, `PartitionLen.weight`.
  - `\label{cp-partition}`: `ColoredSeq.sortedPartition`.
  - `\label{lambda}`: `descentPrefixCount`, `ColoredSeq.toPartition`.
  - `\label{partition and cor-p}`: `PartitionLen.actColoredPerm`, `PartitionLen.IsCompatible`.
  - `\label{1st bijection}`: `sum_descentPrefixCount_eq`, `firstBijection`,
    `maxVal_firstBijection`, `weight_firstBijection`.
  - `\label{bijection example 1}`: `firstBijection_witness`.
  - `\label{first identity}`: `partitionGenSeries`, `partitionGenSeries_mul_prod_one_sub`,
    `fiberSeries`, `fiberSeries_mul_prod_one_sub`, `fiberSeries_eq_mul_inv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_13941

private lemma lt_irrefl_of' {α : Type*} (O : LinearOrder α) (a : α) : ¬ O.lt a a :=
  @lt_irrefl α O.toPreorder a
private lemma lt_asymm_of' {α : Type*} (O : LinearOrder α) {a b : α} (h : O.lt a b) : ¬ O.lt b a :=
  @lt_asymm α O.toPreorder a b h
private lemma lt_trans_of' {α : Type*} (O : LinearOrder α) {a b c : α}
    (hab : O.lt a b) (hbc : O.lt b c) : O.lt a c := @lt_trans α O.toPreorder a b c hab hbc
private lemma lt_trichotomy_of' {α : Type*} (O : LinearOrder α) (a b : α) :
    O.lt a b ∨ a = b ∨ O.lt b a := @lt_trichotomy α O a b

private lemma orderIso_fin_unique {n : ℕ} (O : LinearOrder (Fin n))
    (e₁ e₂ : @OrderIso (Fin n) (Fin n) inferInstance O.toLE) : e₁ = e₂ := by
  ext i
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    have hlt : ∀ j : Fin n, j < i → e₁ j = e₂ j :=
      fun j hj ↦ Fin.ext (ih j.val (hi ▸ hj) j rfl)
    rcases lt_trichotomy_of' O (e₁ i) (e₂ i) with h12 | heq | h21
    · let j : Fin n := e₂.toEquiv.symm (e₁ i)
      have hj : e₂ j = e₁ i := e₂.toEquiv.apply_symm_apply (e₁ i)
      have hji : j < i :=
        (@OrderIso.lt_iff_lt (Fin n) (Fin n) inferInstance O.toPreorder e₂ j i).mp
          (by rw [hj]; exact h12)
      exact absurd (e₁.toEquiv.injective ((hlt j hji).trans hj)) (ne_of_lt hji)
    · exact congrArg Fin.val heq
    · let j : Fin n := e₁.toEquiv.symm (e₂ i)
      have hj : e₁ j = e₂ i := e₁.toEquiv.apply_symm_apply (e₂ i)
      have hji : j < i :=
        (@OrderIso.lt_iff_lt (Fin n) (Fin n) inferInstance O.toPreorder e₁ j i).mp
          (by rw [hj]; exact h21)
      exact absurd (e₂.toEquiv.injective ((hlt j hji).symm.trans hj)) (ne_of_lt hji)

/-! ### Colored sequences $\mathbb{N}_0^{r,n}$ -/

/-- A sequence $f = (f_1^{cf_1}, \dots, f_n^{cf_n}) \in \mathbb{N}_0^{r,n}$ of $r$-colored
nonnegative integers where $0$ carries color $0$. -/
abbrev ColoredSeq (r n : ℕ) := Fin n → ColoredNat r

namespace ColoredSeq
variable {r n : ℕ}

/-- The maximum underlying integer value $\max(f) = \max_{i \in [n]} f_i$ (`0` when `n = 0`). -/
def maxVal (f : ColoredSeq r n) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ (f i).val

theorem maxVal_def (f : ColoredSeq r n) :
    f.maxVal = Finset.univ.sup fun i : Fin n ↦ (f i).val := rfl

@[simp, grind =]
theorem maxVal_zero_len (f : ColoredSeq r 0) : f.maxVal = 0 := rfl

theorem val_le_maxVal (f : ColoredSeq r n) (i : Fin n) : (f i).val ≤ f.maxVal :=
  Finset.le_sup (f := fun j : Fin n ↦ (f j).val) (Finset.mem_univ i)

theorem maxVal_le_iff {f : ColoredSeq r n} {k : ℕ} :
    f.maxVal ≤ k ↔ ∀ i : Fin n, (f i).val ≤ k := by
  simp [maxVal_def]

/-- The sum of underlying integer values $|f| = \sum_{i = 1}^n f_i$. -/
def weight (f : ColoredSeq r n) : ℕ :=
  ∑ i : Fin n, (f i).val

theorem weight_def (f : ColoredSeq r n) : f.weight = ∑ i : Fin n, (f i).val := rfl

@[simp, grind =]
theorem weight_zero_len (f : ColoredSeq r 0) : f.weight = 0 := rfl

theorem weight_le_mul_maxVal (f : ColoredSeq r n) : f.weight ≤ n * f.maxVal := by
  calc
    f.weight = ∑ i : Fin n, (f i).val := rfl
    _ ≤ ∑ _i : Fin n, f.maxVal := Finset.sum_le_sum fun i _ ↦ val_le_maxVal f i
    _ = n * f.maxVal := by simp

/-- The total color weight $\mathrm{col}(f) = \sum_{i = 1}^n cf_i$. -/
def colWeight (f : ColoredSeq r n) : ℕ :=
  ∑ i : Fin n, (f i).color.val

theorem colWeight_def (f : ColoredSeq r n) : f.colWeight = ∑ i : Fin n, (f i).color.val := rfl

/-- Finiteness of `{f : ColoredSeq r n // f.maxVal ≤ M}` via bounded pairs
`(Fin (M + 1) × Fin r)`. -/
instance instFintypeBounded (r n M : ℕ) : Fintype {f : ColoredSeq r n // f.maxVal ≤ M} :=
  Fintype.ofEquiv
    {g : Fin n → Fin (M + 1) × Fin r // ∀ i : Fin n, (g i).1.val = 0 → (g i).2.val = 0}
    { toFun := fun g ↦
        ⟨fun i ↦ ⟨(g.1 i).1.val, (g.1 i).2, g.2 i⟩,
          maxVal_le_iff.mpr fun i ↦ Nat.lt_succ_iff.mp (g.1 i).1.isLt⟩
      invFun := fun f ↦
        ⟨fun i ↦ (⟨(f.1 i).val, Nat.lt_succ_of_le (maxVal_le_iff.mp f.2 i)⟩, (f.1 i).color),
          fun i h ↦ (f.1 i).color_eq_zero_of_val_eq_zero h⟩
      left_inv := fun g ↦ by ext i <;> rfl
      right_inv := fun f ↦ by ext i <;> rfl }

end ColoredSeq

/-! ### Canonical colored permutation $\gamma_{\mathcal{O}}(f)$ -/

section ToColoredPerm

/-- Lexicographic key $((f_i).\mathrm{val}, (i + 1)^{cf_i}) \in \mathbb{N} \times_{\mathrm{lex}}
\mathfrak{C}(r, n)$ sorting positions of `f : ColoredSeq r n` by value then by `O`. -/
def seqSortKey {r n : ℕ} (f : ColoredSeq r n) (i : Fin n) : ℕ ×ₗ ColoredEntry r n :=
  toLex ((f i).val, ColoredEntry.posEntry i (f i).color)

theorem seqSortKey_injective {r n : ℕ} (f : ColoredSeq r n) :
    Function.Injective (seqSortKey f) := by
  intro i j h
  have hp := Prod.ext_iff.mp (congrArg ofLex h)
  exact (ColoredEntry.posEntry_inj.mp hp.2).1

/-- Strict total order on `Fin n` induced by `seqSortKey f` under `(Nat.lt, O.lt)`. -/
@[instance_reducible]
def seqSortOrder {r n : ℕ} (O : LinearOrder (ColoredEntry r n)) (f : ColoredSeq r n) :
    LinearOrder (Fin n) :=
  let _ : LinearOrder (ColoredEntry r n) := O
  LinearOrder.lift' (seqSortKey f) (seqSortKey_injective f)

theorem seqSortOrder_lt_iff {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (f : ColoredSeq r n) (i j : Fin n) :
    (seqSortOrder O f).lt i j ↔
      (f i).val < (f j).val ∨
        ((f i).val = (f j).val ∧
          O.lt (ColoredEntry.posEntry i (f i).color) (ColoredEntry.posEntry j (f j).color)) := by
  let _ : LinearOrder (ColoredEntry r n) := O
  change seqSortKey f i < seqSortKey f j ↔ _
  simp [seqSortKey, Prod.Lex.toLex_lt_toLex]

/-- Order isomorphism from `Fin n` with its canonical order to `Fin n` equipped with `O`. -/
def finOrderIsoOfLinearOrder {n : ℕ} (O : LinearOrder (Fin n)) :
    @OrderIso (Fin n) (Fin n) inferInstance O.toLE :=
  let _ : LinearOrder (Fin n) := O
  let s : Finset (Fin n) := @Finset.univ (Fin n) _
  let e := @Finset.orderIsoOfFin (Fin n) O s n (Fintype.card_fin n)
  { toEquiv := e.toEquiv.trans
      { toFun := fun x ↦ x.1
        invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    map_rel_iff' := e.map_rel_iff' }

/-- The canonical colored permutation $\gamma_{\mathcal{O}}(f) \in \mathfrak{G}(r, n)$ obtained by
grouping indices of `f` by increasing value and sorting each level set under `O`. -/
def toColoredPerm {r n : ℕ} (O : LinearOrder (ColoredEntry r n)) (f : ColoredSeq r n) :
    ColoredPerm r n :=
  let e := finOrderIsoOfLinearOrder (seqSortOrder O f)
  ⟨e.toEquiv, fun k ↦ (f (e k)).color⟩

@[simp, grind =]
theorem toColoredPerm_colorVec {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (f : ColoredSeq r n) (k : Fin n) :
    (toColoredPerm O f).colorVec k = (f ((toColoredPerm O f).perm k)).color := rfl

@[simp, grind =]
theorem toColoredPerm_entry {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (f : ColoredSeq r n) (k : Fin n) :
    (toColoredPerm O f).entry k =
      ColoredEntry.posEntry ((toColoredPerm O f).perm k)
        (f ((toColoredPerm O f).perm k)).color := rfl

theorem toColoredPerm_lt_iff {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (f : ColoredSeq r n) (a b : Fin n) :
    a < b ↔
      (f ((toColoredPerm O f).perm a)).val < (f ((toColoredPerm O f).perm b)).val ∨
        ((f ((toColoredPerm O f).perm a)).val = (f ((toColoredPerm O f).perm b)).val ∧
          O.lt ((toColoredPerm O f).entry a) ((toColoredPerm O f).entry b)) := by
  let e := finOrderIsoOfLinearOrder (seqSortOrder O f)
  have hord : a < b ↔ (seqSortOrder O f).lt (e a) (e b) :=
    (@OrderIso.lt_iff_lt (Fin n) (Fin n) inferInstance (seqSortOrder O f).toPreorder e a b).symm
  exact hord.trans (seqSortOrder_lt_iff O f (e a) (e b))

theorem monotone_val_toColoredPerm {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (f : ColoredSeq r n) :
    Monotone fun k : Fin n ↦ (f ((toColoredPerm O f).perm k)).val := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · rcases (toColoredPerm_lt_iff O f a b).mp hlt with hval | ⟨hval, _⟩
    · exact hval.le
    · exact hval.le

theorem lt_entry_toColoredPerm_of_val_eq {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (f : ColoredSeq r n) {a b : Fin n} (hab : a < b)
    (hval : (f ((toColoredPerm O f).perm a)).val = (f ((toColoredPerm O f).perm b)).val) :
    O.lt ((toColoredPerm O f).entry a) ((toColoredPerm O f).entry b) := by
  rcases (toColoredPerm_lt_iff O f a b).mp hab with hlt | ⟨_, hO⟩
  · omega
  · exact hO

/-- Unique characterization of `toColoredPerm O f = γ`. -/
theorem toColoredPerm_eq_iff {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (f : ColoredSeq r n) (γ : ColoredPerm r n) :
    toColoredPerm O f = γ ↔
      (∀ k : Fin n, (f (γ.perm k)).color = γ.colorVec k) ∧
        Monotone (fun k : Fin n ↦ (f (γ.perm k)).val) ∧
        ∀ a b : Fin n, a < b →
          (f (γ.perm a)).val = (f (γ.perm b)).val → O.lt (γ.entry a) (γ.entry b) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨fun k ↦ rfl, monotone_val_toColoredPerm O f,
      fun _ _ hab hval ↦ lt_entry_toColoredPerm_of_val_eq O f hab hval⟩
  · rintro ⟨hcol, hmono, htie⟩
    have hperm : (toColoredPerm O f).perm = γ.perm := by
      let _ : LinearOrder (ColoredEntry r n) := O
      have hstrict : @StrictMono (Fin n) (Fin n) inferInstance (seqSortOrder O f).toPreorder
          (fun k : Fin n ↦ γ.perm k) := by
        intro a b hab
        rw [seqSortOrder_lt_iff]
        rcases lt_or_eq_of_le (hmono hab.le) with hval | hval
        · exact Or.inl hval
        · refine Or.inr ⟨hval, ?_⟩
          have h1 : ColoredEntry.posEntry (γ.perm a) (f (γ.perm a)).color = γ.entry a := by
            rw [hcol a]; rfl
          have h2 : ColoredEntry.posEntry (γ.perm b) (f (γ.perm b)).color = γ.entry b := by
            rw [hcol b]; rfl
          rw [h1, h2]
          exact htie a b hab hval
      let e' : @OrderIso (Fin n) (Fin n) inferInstance (seqSortOrder O f).toLE :=
        { toEquiv := γ.perm
          map_rel_iff' := @StrictMono.le_iff_le (Fin n) (Fin n) inferInstance
            (seqSortOrder O f).toPreorder _ hstrict }
      let e := finOrderIsoOfLinearOrder (seqSortOrder O f)
      exact congrArg RelIso.toEquiv (orderIso_fin_unique (seqSortOrder O f) e e')
    ext k
    · exact congrArg Fin.val (Equiv.congr_fun hperm k)
    · simp only [toColoredPerm_colorVec, Equiv.congr_fun hperm k, hcol k]

@[simp, grind =]
theorem colWeight_toColoredPerm {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (f : ColoredSeq r n) :
    (toColoredPerm O f).colWeight = f.colWeight := by
  rw [ColoredPerm.colWeight_def, ColoredSeq.colWeight_def]
  exact Equiv.sum_comp (toColoredPerm O f).perm (fun i : Fin n ↦ (f i).color.val)

theorem maxVal_eq_val_last {r m : ℕ} (O : LinearOrder (ColoredEntry r (m + 1)))
    (f : ColoredSeq r (m + 1)) :
    f.maxVal = (f ((toColoredPerm O f).perm (Fin.last m))).val := by
  apply le_antisymm
  · rw [ColoredSeq.maxVal_le_iff]
    intro i
    have hk : ∃ k : Fin (m + 1), (toColoredPerm O f).perm k = i :=
      ⟨(toColoredPerm O f).perm.symm i, by simp⟩
    obtain ⟨k, rfl⟩ := hk
    exact monotone_val_toColoredPerm O f (Fin.le_last k)
  · exact ColoredSeq.val_le_maxVal f _

/-- Concrete sequence $f = (4^2, 3^1, 0, 2^2, 4^1, 3^1) \in \mathbb{N}_0^{3, 6}$. -/
def witnessSeqFin6 : ColoredSeq 3 6 :=
  ![⟨4, 2, by decide⟩, ⟨3, 1, by decide⟩, ColoredNat.zero,
    ⟨2, 2, by decide⟩, ⟨4, 1, by decide⟩, ⟨3, 1, by decide⟩]

/-- Verification of $\gamma_{\mathcal{Q}}(f)$ and $\gamma_{\mathcal{P}}(f)$ on
`witnessSeqFin6`. -/
theorem toColoredPerm_ar_bz_witness :
    let γAR : ColoredPerm 3 6 :=
      ⟨mkPermFin ![2, 3, 1, 5, 0, 4] ![4, 2, 0, 1, 5, 3] (by decide) (by decide),
        ![0, 2, 1, 1, 2, 1]⟩
    let γBZ : ColoredPerm 3 6 :=
      ⟨mkPermFin ![2, 3, 5, 1, 4, 0] ![5, 3, 0, 1, 4, 2] (by decide) (by decide),
        ![0, 2, 1, 1, 1, 2]⟩
    toColoredPerm (arLinearOrder 3 6) witnessSeqFin6 = γAR ∧
      toColoredPerm (bzLinearOrder 3 6) witnessSeqFin6 = γBZ := by
  intro γAR γBZ
  refine ⟨(toColoredPerm_eq_iff _ _ _).mpr ⟨?_, ?_, ?_⟩,
    (toColoredPerm_eq_iff _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · intro k; fin_cases k <;> decide
  · intro a b hab; fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  · intro a b hab hval
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | exact absurd hval (by decide) | decide
  · intro k; fin_cases k <;> decide
  · intro a b hab; fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  · intro a b hab hval
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | exact absurd hval (by decide) | decide

end ToColoredPerm

/-! ### Partitions of length $n$ ($\mathscr{P}_n$), compatibility, and action $\lambda^\gamma$ -/

/-- A partition of length $n$: a weakly increasing tuple $0 \le \lambda_1 \le \dots \le \lambda_n$
of nonnegative integers. -/
@[ext]
structure PartitionLen (n : ℕ) where
  /-- Parts $\lambda_1 \le \dots \le \lambda_n$ indexed by `Fin n`. -/
  parts : Fin n → ℕ
  /-- Weak monotonicity $\lambda_i \le \lambda_j$ for $i \le j$. -/
  monotone : Monotone parts
  deriving DecidableEq

namespace PartitionLen
variable {r n : ℕ}

/-- Maximum part $\max(\lambda)$ (`0` when `n = 0`). -/
def maxVal (lam : PartitionLen n) : ℕ :=
  Finset.univ.sup lam.parts

@[simp, grind =]
theorem maxVal_zero_len (lam : PartitionLen 0) : lam.maxVal = 0 := rfl

theorem parts_le_maxVal (lam : PartitionLen n) (i : Fin n) : lam.parts i ≤ lam.maxVal :=
  Finset.le_sup (f := lam.parts) (Finset.mem_univ i)

theorem maxVal_le_iff {lam : PartitionLen n} {k : ℕ} :
    lam.maxVal ≤ k ↔ ∀ i : Fin n, lam.parts i ≤ k := by
  simp [maxVal]

theorem maxVal_eq_parts_last {m : ℕ} (lam : PartitionLen (m + 1)) :
    lam.maxVal = lam.parts (Fin.last m) :=
  le_antisymm ((maxVal_le_iff).mpr fun i ↦ lam.monotone (Fin.le_last i))
    (parts_le_maxVal lam (Fin.last m))

/-- Total weight $|\lambda| = \sum_{i = 1}^n \lambda_i$. -/
def weight (lam : PartitionLen n) : ℕ :=
  ∑ i : Fin n, lam.parts i

theorem weight_def (lam : PartitionLen n) : lam.weight = ∑ i : Fin n, lam.parts i := rfl

@[simp, grind =]
theorem weight_zero_len (lam : PartitionLen 0) : lam.weight = 0 := rfl

theorem weight_le_mul_maxVal (lam : PartitionLen n) : lam.weight ≤ n * lam.maxVal := by
  calc
    lam.weight = ∑ i : Fin n, lam.parts i := rfl
    _ ≤ ∑ _i : Fin n, lam.maxVal := Finset.sum_le_sum fun i _ ↦ parts_le_maxVal lam i
    _ = n * lam.maxVal := by simp

/-- Extended sequence $(\lambda_0, \lambda_1, \dots, \lambda_n)$ with $\lambda_0 = 0$. -/
def extParts (lam : PartitionLen n) (j : Fin (n + 1)) : ℕ :=
  Fin.cases 0 lam.parts j

@[simp, grind =] theorem extParts_zero (lam : PartitionLen n) : lam.extParts 0 = 0 := rfl
@[simp, grind =] theorem extParts_succ (lam : PartitionLen n) (i : Fin n) :
    lam.extParts i.succ = lam.parts i := rfl

theorem monotone_extParts (lam : PartitionLen n) : Monotone lam.extParts := by
  intro a b hab
  induction a using Fin.cases with
  | zero => simp
  | succ i =>
    induction b using Fin.cases with
    | zero => exact absurd hab (not_le.mpr (Fin.succ_pos i))
    | succ j => exact lam.monotone (Fin.succ_le_succ_iff.mp hab)

/-- Finiteness of `{lam : PartitionLen n // lam.maxVal ≤ M}` via
`{f : Fin n → Fin (M + 1) // Monotone f}`. -/
instance instFintypeBounded (n M : ℕ) : Fintype {lam : PartitionLen n // lam.maxVal ≤ M} :=
  Fintype.ofEquiv {f : Fin n → Fin (M + 1) // Monotone f}
    { toFun := fun f ↦
        ⟨⟨fun i ↦ (f.1 i).val, fun a b hab ↦ f.2 hab⟩,
          maxVal_le_iff.mpr fun i ↦ Nat.lt_succ_iff.mp (f.1 i).isLt⟩
      invFun := fun lam ↦
        ⟨fun i ↦ ⟨lam.1.parts i, Nat.lt_succ_of_le (maxVal_le_iff.mp lam.2 i)⟩,
          fun a b hab ↦ lam.1.monotone hab⟩
      left_inv := fun f ↦ by ext i; rfl
      right_inv := fun lam ↦ by ext i; rfl }

/-- A partition `lam` is $\gamma$-*compatible* under `O` if $\lambda_j < \lambda_{j + 1}$ for
every $j \in \mathrm{Des}_{\mathcal{O}}(\gamma)$ (with $\lambda_0 = 0$). -/
def IsCompatible [NeZero r] (O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (lam : PartitionLen n) : Prop :=
  ∀ j ∈ descentSet O γ, lam.extParts j.castSucc < lam.extParts j.succ

/-- Action $\lambda^\gamma \in \mathbb{N}_0^{r, n}$ placing $\lambda_k^{c_k}$ at position $\pi(k)$
for $\gamma = (\pi(1)^{c_1}, \dots, \pi(n)^{c_n})$ whenever `lam` is $\gamma$-compatible under a
positive-dominant order `O`. -/
def actColoredPerm [NeZero r] {O : LinearOrder (ColoredEntry r n)} (hO : IsPositiveDominant O)
    (lam : PartitionLen n) (γ : ColoredPerm r n) (hcompat : lam.IsCompatible O γ) :
    ColoredSeq r n :=
  fun i ↦
    let k : Fin n := γ.perm.symm i
    ⟨lam.parts k, γ.colorVec k, by
      intro hval
      rcases Nat.eq_zero_or_pos (γ.colorVec k).val with hc0 | hcpos
      · exact hc0
      · exfalso
        have hdes : ∀ k' : Fin n, 0 < (γ.colorVec k').val →
            ∃ j : Fin n, j ∈ descentSet O γ ∧ j ≤ k' := by
          intro k'
          induction hk : k'.val using Nat.strong_induction_on generalizing k' with
          | ind d ih =>
            intro hck
            rcases n with _ | m
            · exact Fin.elim0 k'
            · rcases d with _ | d'
              · have hk0 : k' = 0 := Fin.ext hk
                exact ⟨0, (hO.zero_mem_descentSet_iff γ).mpr (hk0 ▸ hck), hk0 ▸ le_rfl⟩
              · let j₀ : Fin m := ⟨d', by omega⟩
                have hkm : k' = j₀.succ := Fin.ext hk
                by_cases hj : j₀.succ ∈ descentSet O γ
                · exact ⟨j₀.succ, hj, hkm ▸ le_rfl⟩
                · have hnotlt : ¬ O.lt (γ.entry j₀.succ) (γ.entry j₀.castSucc) := by
                    rwa [succ_mem_descentSet_iff] at hj
                  have hcprev : 0 < (γ.colorVec j₀.castSucc).val := by
                    rcases Nat.eq_zero_or_pos (γ.colorVec j₀.castSucc).val with hc0 | hcp
                    · exact absurd
                        (hO.lt_of_color_pos_of_color_eq_zero (hkm ▸ hck) hc0)
                        hnotlt
                    · exact hcp
                  obtain ⟨j, hjdes, hjle⟩ := ih d' (by omega) j₀.castSucc rfl hcprev
                  exact ⟨j, hjdes, hjle.trans (hkm ▸ Fin.castSucc_le_succ j₀)⟩
        obtain ⟨j, hjdes, hjle⟩ := hdes k hcpos
        have hlt : lam.extParts j.castSucc < lam.extParts j.succ := hcompat j hjdes
        have hle : lam.extParts j.succ ≤ lam.parts k := lam.monotone hjle
        omega⟩

@[simp, grind =]
theorem actColoredPerm_perm_val [NeZero r] {O : LinearOrder (ColoredEntry r n)}
    (hO : IsPositiveDominant O) (lam : PartitionLen n) (γ : ColoredPerm r n)
    (hcompat : lam.IsCompatible O γ) (k : Fin n) :
    (lam.actColoredPerm hO γ hcompat (γ.perm k)).val = lam.parts k := by
  simp [actColoredPerm]

@[simp, grind =]
theorem actColoredPerm_perm_color [NeZero r] {O : LinearOrder (ColoredEntry r n)}
    (hO : IsPositiveDominant O) (lam : PartitionLen n) (γ : ColoredPerm r n)
    (hcompat : lam.IsCompatible O γ) (k : Fin n) :
    (lam.actColoredPerm hO γ hcompat (γ.perm k)).color = γ.colorVec k := by
  simp [actColoredPerm]

end PartitionLen

/-- The sorted value partition $(f_{\pi(1)}, \dots, f_{\pi(n)}) \in \mathscr{P}_n$ associated to
`f : ColoredSeq r n` under `O` (Example 3.5). -/
def ColoredSeq.sortedPartition {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (f : ColoredSeq r n) : PartitionLen n :=
  ⟨fun k ↦ (f ((toColoredPerm O f).perm k)).val, monotone_val_toColoredPerm O f⟩

@[simp, grind =]
theorem ColoredSeq.sortedPartition_parts {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (f : ColoredSeq r n) (k : Fin n) :
    (f.sortedPartition O).parts k = (f ((toColoredPerm O f).perm k)).val := rfl

/-! ### The first Garsia--Gessel bijection (Proposition 3.6 and Lemma 3.8) -/

section FirstBijection
variable {r n : ℕ} [NeZero r]

/-- Number of descents of `γ` at positions $j \le k$:
$\#\{j \in \mathrm{Des}_{\mathcal{O}}(\gamma) \mid j \le k\}$. -/
def descentPrefixCount (O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (k : Fin n) : ℕ :=
  ((descentSet O γ).filter fun j : Fin n ↦ j ≤ k).card

theorem descentPrefixCount_def (O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (k : Fin n) :
    descentPrefixCount O γ k = ((descentSet O γ).filter fun j : Fin n ↦ j ≤ k).card := rfl

theorem descentPrefixCount_zero {m : ℕ} (O : LinearOrder (ColoredEntry r (m + 1)))
    (γ : ColoredPerm r (m + 1)) :
    descentPrefixCount O γ 0 = if (0 : Fin (m + 1)) ∈ descentSet O γ then 1 else 0 := by
  rw [descentPrefixCount_def]
  have hfilt : ((descentSet O γ).filter fun j : Fin (m + 1) ↦ j ≤ 0) =
      if (0 : Fin (m + 1)) ∈ descentSet O γ then {0} else ∅ := by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · split_ifs with h0 <;> simp [h0]
    · split_ifs with h0 <;> simp [Fin.succ_ne_zero]
  rw [hfilt]
  split_ifs <;> simp

theorem descentPrefixCount_succ {m : ℕ} (O : LinearOrder (ColoredEntry r (m + 1)))
    (γ : ColoredPerm r (m + 1)) (k : Fin m) :
    descentPrefixCount O γ k.succ =
      descentPrefixCount O γ k.castSucc +
        if k.succ ∈ descentSet O γ then 1 else 0 := by
  rw [descentPrefixCount_def, descentPrefixCount_def]
  have hdisj : Disjoint
      ((descentSet O γ).filter fun j : Fin (m + 1) ↦ j ≤ k.castSucc)
      (if k.succ ∈ descentSet O γ then {k.succ} else ∅) := by
    split_ifs with hk
    · rw [Finset.disjoint_singleton_right, Finset.mem_filter]
      rintro ⟨_, hle⟩
      exact absurd hle (not_le.mpr Fin.castSucc_lt_succ)
    · exact Finset.disjoint_empty_right _
  have hunion : ((descentSet O γ).filter fun j : Fin (m + 1) ↦ j ≤ k.succ) =
      ((descentSet O γ).filter fun j : Fin (m + 1) ↦ j ≤ k.castSucc) ∪
        (if k.succ ∈ descentSet O γ then {k.succ} else ∅) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hj, hle⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inr (by simp [hj])
      · refine Or.inl ⟨hj, ?_⟩
        exact Nat.le_of_lt_succ hlt
    · rintro (⟨hj, hle⟩ | hmem)
      · exact ⟨hj, hle.trans (Fin.castSucc_le_succ k)⟩
      · split_ifs at hmem with hk
        · obtain rfl := Finset.mem_singleton.mp hmem
          exact ⟨hk, le_rfl⟩
        · exact absurd hmem (Finset.notMem_empty _)
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  split_ifs <;> simp

theorem descentPrefixCount_last {m : ℕ} (O : LinearOrder (ColoredEntry r (m + 1)))
    (γ : ColoredPerm r (m + 1)) :
    descentPrefixCount O γ (Fin.last m) = des O γ := by
  rw [descentPrefixCount_def, des_def]
  congr 1
  ext j
  simp [Fin.le_last]

/-- Sum of prefix descent counts equals $n \cdot \mathrm{des}_{\mathcal{O}}(\gamma) -
\mathrm{maj}_{\mathcal{O}}(\gamma)$. -/
theorem sum_descentPrefixCount_eq (O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) :
    ∑ k : Fin n, descentPrefixCount O γ k = n * des O γ - maj O γ := by
  have hswap : ∑ k : Fin n, descentPrefixCount O γ k =
      ∑ j ∈ descentSet O γ, (Finset.univ.filter fun k : Fin n ↦ j ≤ k).card := by
    simp only [descentPrefixCount_def, Finset.card_filter]
    rw [Finset.sum_comm]
  have hcard : ∀ j : Fin n, (Finset.univ.filter fun k : Fin n ↦ j ≤ k).card = n - j.val := by
    intro j
    have heq : (Finset.univ.filter fun k : Fin n ↦ j ≤ k).image Fin.val =
        Finset.Ico j.val n := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hjk, rfl⟩
        exact ⟨hjk, k.isLt⟩
      · rintro ⟨hjx, hxn⟩
        exact ⟨⟨x, hxn⟩, hjx, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ico]
  rw [hswap]
  have hsum : ∑ j ∈ descentSet O γ, (n - j.val) + maj O γ = n * des O γ := by
    rw [maj_def, ← Finset.sum_add_distrib]
    have hcongr : ∑ j ∈ descentSet O γ, (n - j.val + j.val) = ∑ _j ∈ descentSet O γ, n :=
      Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel j.isLt.le
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, des_def]
  calc
    ∑ j ∈ descentSet O γ, (Finset.univ.filter fun k : Fin n ↦ j ≤ k).card
        = ∑ j ∈ descentSet O γ, (n - j.val) := Finset.sum_congr rfl fun j _ ↦ hcard j
    _ = n * des O γ - maj O γ := Nat.eq_sub_of_add_eq hsum

/-- The partition $\lambda(f) \in \mathscr{P}_n$ constructed from `f : ColoredSeq r n` in
Proposition 3.6:
$\lambda_i = f_{\pi(i)} - \#\{j \in \mathrm{Des}_{\mathcal{O}}(\gamma_{\mathcal{O}}(f))
\mid j \le i - 1\}$. -/
def ColoredSeq.toPartition (O : LinearOrder (ColoredEntry r n))
    (_hO : IsPositiveDominant O) (f : ColoredSeq r n) : PartitionLen n where
  parts k := (f ((toColoredPerm O f).perm k)).val - descentPrefixCount O (toColoredPerm O f) k
  monotone := by
    rcases n with _ | m
    · intro a; exact Fin.elim0 a
    · rw [Fin.monotone_iff_le_succ]
      intro k
      rw [descentPrefixCount_succ]
      set γ := toColoredPerm O f
      by_cases hk : k.succ ∈ descentSet O γ
      · simp only [hk, ↓reduceIte]
        have hlt_entry : O.lt (γ.entry k.succ) (γ.entry k.castSucc) :=
          (succ_mem_descentSet_iff O γ k).mp hk
        have hle_val : (f (γ.perm k.castSucc)).val ≤ (f (γ.perm k.succ)).val :=
          monotone_val_toColoredPerm O f (Fin.castSucc_le_succ k)
        have hlt_val : (f (γ.perm k.castSucc)).val < (f (γ.perm k.succ)).val := by
          refine lt_of_le_of_ne hle_val fun heq ↦ ?_
          exact lt_asymm_of' O hlt_entry
            (lt_entry_toColoredPerm_of_val_eq O f Fin.castSucc_lt_succ heq)
        omega
      · simp only [hk, ↓reduceIte, add_zero]
        have hle_val : (f (γ.perm k.castSucc)).val ≤ (f (γ.perm k.succ)).val :=
          monotone_val_toColoredPerm O f (Fin.castSucc_le_succ k)
        exact Nat.sub_le_sub_right hle_val _

theorem ColoredSeq.toPartition_parts (O : LinearOrder (ColoredEntry r n))
    (hO : IsPositiveDominant O) (f : ColoredSeq r n) (k : Fin n) :
    (f.toPartition O hO).parts k =
      (f ((toColoredPerm O f).perm k)).val - descentPrefixCount O (toColoredPerm O f) k := rfl

theorem descentPrefixCount_le_val_perm (O : LinearOrder (ColoredEntry r n))
    (hO : IsPositiveDominant O) (f : ColoredSeq r n) (k : Fin n) :
    descentPrefixCount O (toColoredPerm O f) k ≤ (f ((toColoredPerm O f).perm k)).val := by
  rcases n with _ | m
  · exact Fin.elim0 k
  · induction hk : k.val generalizing k with
    | zero =>
      have hk0 : k = 0 := Fin.ext hk
      subst hk0
      rw [descentPrefixCount_zero]
      split_ifs with h0
      · have hcpos : 0 < ((toColoredPerm O f).colorVec 0).val :=
          (hO.zero_mem_descentSet_iff (toColoredPerm O f)).mp h0
        rw [toColoredPerm_colorVec] at hcpos
        exact ColoredNat.val_pos_of_color_pos hcpos
      · exact Nat.zero_le _
    | succ d ih =>
      have hkm : k = (⟨d, by omega⟩ : Fin m).succ := Fin.ext hk
      let j₀ : Fin m := ⟨d, by omega⟩
      have hprev : descentPrefixCount O (toColoredPerm O f) j₀.castSucc ≤
          (f ((toColoredPerm O f).perm j₀.castSucc)).val := ih j₀.castSucc rfl
      have hstep := descentPrefixCount_succ O (toColoredPerm O f) j₀
      rw [show k = j₀.succ from hkm, hstep]
      set γ := toColoredPerm O f
      by_cases hj : j₀.succ ∈ descentSet O γ
      · simp only [hj, ↓reduceIte]
        have hlt_entry : O.lt (γ.entry j₀.succ) (γ.entry j₀.castSucc) :=
          (succ_mem_descentSet_iff O γ j₀).mp hj
        have hle_val : (f (γ.perm j₀.castSucc)).val ≤ (f (γ.perm j₀.succ)).val :=
          monotone_val_toColoredPerm O f (Fin.castSucc_le_succ j₀)
        have hlt_val : (f (γ.perm j₀.castSucc)).val < (f (γ.perm j₀.succ)).val := by
          refine lt_of_le_of_ne hle_val fun heq ↦ ?_
          exact lt_asymm_of' O hlt_entry
            (lt_entry_toColoredPerm_of_val_eq O f Fin.castSucc_lt_succ heq)
        omega
      · simp only [hj, ↓reduceIte, add_zero]
        exact hprev.trans (monotone_val_toColoredPerm O f (Fin.castSucc_le_succ j₀))

theorem toPartition_parts_add_descentPrefixCount (O : LinearOrder (ColoredEntry r n))
    (hO : IsPositiveDominant O) (f : ColoredSeq r n) (k : Fin n) :
    (f.toPartition O hO).parts k + descentPrefixCount O (toColoredPerm O f) k =
      (f ((toColoredPerm O f).perm k)).val :=
  Nat.sub_add_cancel (descentPrefixCount_le_val_perm O hO f k)

/-- Inverse of `firstBijection`: reconstructs `f : ColoredSeq r n` from `(γ, lam)` by setting
$f_{\pi(k)} = (\lambda_k + \#\{j \in \mathrm{Des}_{\mathcal{O}}(\gamma) \mid j \le k\})^{c_k}$. -/
def firstBijectionInv (O : LinearOrder (ColoredEntry r n)) (hO : IsPositiveDominant O)
    (p : ColoredPerm r n × PartitionLen n) : ColoredSeq r n :=
  fun i ↦
    let k : Fin n := p.1.perm.symm i
    ⟨p.2.parts k + descentPrefixCount O p.1 k, p.1.colorVec k, by
      intro hval
      rcases Nat.eq_zero_or_pos (p.1.colorVec k).val with hc0 | hcpos
      · exact hc0
      · exfalso
        have hdes : ∀ k' : Fin n, 0 < (p.1.colorVec k').val →
            ∃ j : Fin n, j ∈ descentSet O p.1 ∧ j ≤ k' := by
          intro k'
          induction hk : k'.val using Nat.strong_induction_on generalizing k' with
          | ind d ih =>
            intro hck
            rcases n with _ | m
            · exact Fin.elim0 k'
            · rcases d with _ | d'
              · have hk0 : k' = 0 := Fin.ext hk
                exact ⟨0, (hO.zero_mem_descentSet_iff p.1).mpr (hk0 ▸ hck), hk0 ▸ le_rfl⟩
              · let j₀ : Fin m := ⟨d', by omega⟩
                have hkm : k' = j₀.succ := Fin.ext hk
                by_cases hj : j₀.succ ∈ descentSet O p.1
                · exact ⟨j₀.succ, hj, hkm ▸ le_rfl⟩
                · have hnotlt : ¬ O.lt (p.1.entry j₀.succ) (p.1.entry j₀.castSucc) := by
                    rwa [succ_mem_descentSet_iff] at hj
                  have hcprev : 0 < (p.1.colorVec j₀.castSucc).val := by
                    rcases Nat.eq_zero_or_pos (p.1.colorVec j₀.castSucc).val with hc0 | hcp
                    · exact absurd
                        (hO.lt_of_color_pos_of_color_eq_zero (hkm ▸ hck) hc0)
                        hnotlt
                    · exact hcp
                  obtain ⟨j, hjdes, hjle⟩ := ih d' (by omega) j₀.castSucc rfl hcprev
                  exact ⟨j, hjdes, hjle.trans (hkm ▸ Fin.castSucc_le_succ j₀)⟩
        obtain ⟨j, hjdes, hjle⟩ := hdes k hcpos
        have hpos : 0 < descentPrefixCount O p.1 k :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjdes, hjle⟩⟩
        omega⟩

@[simp, grind =]
theorem firstBijectionInv_perm_val (O : LinearOrder (ColoredEntry r n))
    (hO : IsPositiveDominant O) (p : ColoredPerm r n × PartitionLen n) (k : Fin n) :
    (firstBijectionInv O hO p (p.1.perm k)).val = p.2.parts k + descentPrefixCount O p.1 k := by
  simp [firstBijectionInv]

@[simp, grind =]
theorem firstBijectionInv_perm_color (O : LinearOrder (ColoredEntry r n))
    (hO : IsPositiveDominant O) (p : ColoredPerm r n × PartitionLen n) (k : Fin n) :
    (firstBijectionInv O hO p (p.1.perm k)).color = p.1.colorVec k := by
  simp [firstBijectionInv]

private lemma descentPrefixCount_mono (O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) {a b : Fin n} (hab : a ≤ b) :
    descentPrefixCount O γ a ≤ descentPrefixCount O γ b := by
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.trans hab⟩

theorem toColoredPerm_firstBijectionInv (O : LinearOrder (ColoredEntry r n))
    (hO : IsPositiveDominant O) (p : ColoredPerm r n × PartitionLen n) :
    toColoredPerm O (firstBijectionInv O hO p) = p.1 := by
  rw [toColoredPerm_eq_iff]
  refine ⟨fun k ↦ firstBijectionInv_perm_color O hO p k, ?_, ?_⟩
  · rcases n with _ | m
    · intro a; exact Fin.elim0 a
    · rw [Fin.monotone_iff_le_succ]
      intro k
      simp only [firstBijectionInv_perm_val, descentPrefixCount_succ]
      have hpart := p.2.monotone (Fin.castSucc_le_succ k)
      omega
  · intro a b hab hval
    rcases n with _ | m
    · exact Fin.elim0 a
    · simp only [firstBijectionInv_perm_val] at hval
      have hpart : p.2.parts a ≤ p.2.parts b := p.2.monotone hab.le
      have hdesc : descentPrefixCount O p.1 a ≤ descentPrefixCount O p.1 b :=
        descentPrefixCount_mono O p.1 hab.le
      have hdesc_eq : descentPrefixCount O p.1 a = descentPrefixCount O p.1 b := by omega
      have hchain : ∀ d : ℕ, ∀ hd : a.val + d ≤ b.val,
          d = 0 ∨ O.lt (p.1.entry a) (p.1.entry ⟨a.val + d, by omega⟩) := by
        intro d
        induction d with
        | zero => intro _; exact Or.inl rfl
        | succ d ih =>
          intro hd
          right
          let c₁ : Fin (m + 1) := ⟨a.val + d, by omega⟩
          let c₂ : Fin m := ⟨a.val + d, by omega⟩
          have hc₂_cast : c₂.castSucc = c₁ := Fin.ext rfl
          have hc₂_succ : c₂.succ = ⟨a.val + (d + 1), by omega⟩ := Fin.ext (by simp [c₂]; omega)
          have hnotdes : c₂.succ ∉ descentSet O p.1 := by
            intro hmem
            have hstep := descentPrefixCount_succ O p.1 c₂
            have hle_cb : descentPrefixCount O p.1 c₂.succ ≤ descentPrefixCount O p.1 b :=
              descentPrefixCount_mono O p.1 (by change a.val + d + 1 ≤ b.val; omega)
            have hge_ac : descentPrefixCount O p.1 a ≤ descentPrefixCount O p.1 c₂.castSucc :=
              descentPrefixCount_mono O p.1 (by change a.val ≤ a.val + d; omega)
            rw [hstep] at hle_cb
            simp only [hmem, ↓reduceIte] at hle_cb
            omega
          rw [succ_mem_descentSet_iff, hc₂_cast, hc₂_succ] at hnotdes
          have hlt_step : O.lt (p.1.entry c₁) (p.1.entry ⟨a.val + (d + 1), by omega⟩) := by
            rcases lt_trichotomy_of' O (p.1.entry c₁) (p.1.entry ⟨a.val + (d + 1), by omega⟩) with
              h | heq | h
            · exact h
            · exact absurd (p.1.entry_injective heq) (Fin.ne_of_lt (by simp [c₁, Fin.lt_def]))
            · exact absurd h hnotdes
          rcases ih (by omega) with rfl | hprev
          · have ha_eq : c₁ = a := Fin.ext (by simp [c₁])
            rw [ha_eq] at hlt_step
            exact hlt_step
          · exact lt_trans_of' O hprev hlt_step
      have hpos_d : 0 < b.val - a.val := by omega
      rcases hchain (b.val - a.val) (by omega) with h0 | hlt
      · omega
      · have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b :=
          Fin.ext (Nat.add_sub_cancel' hab.le)
        rwa [hb_eq] at hlt

/-- Lemma 3.8: for any positive-dominant ordering $\mathcal{O}$ on
$\mathfrak{C}(r, n)$, $f \mapsto (\gamma_{\mathcal{O}}(f), \lambda(f))$ is a bijection
$\mathbb{N}_0^{r, n} \simeq \mathfrak{G}(r, n) \times \mathscr{P}_n$. -/
noncomputable def firstBijection (O : LinearOrder (ColoredEntry r n)) (hO : IsPositiveDominant O) :
    ColoredSeq r n ≃ ColoredPerm r n × PartitionLen n where
  toFun f := (toColoredPerm O f, f.toPartition O hO)
  invFun := firstBijectionInv O hO
  left_inv f := by
    ext i
    · have hperm : (toColoredPerm O f).perm ((toColoredPerm O f).perm.symm i) = i := by simp
      have hval := toPartition_parts_add_descentPrefixCount O hO f ((toColoredPerm O f).perm.symm i)
      simp only [firstBijectionInv, hperm] at hval ⊢
      exact hval
    · simp [firstBijectionInv]
  right_inv p := by
    have hperm := toColoredPerm_firstBijectionInv O hO p
    refine Prod.ext hperm ?_
    ext k
    have hval1 :
        (firstBijectionInv O hO p ((toColoredPerm O (firstBijectionInv O hO p)).perm k)).val =
          (firstBijectionInv O hO p (p.1.perm k)).val := by rw [hperm]
    have hdesc1 : descentPrefixCount O (toColoredPerm O (firstBijectionInv O hO p)) k =
        descentPrefixCount O p.1 k := by rw [hperm]
    rw [ColoredSeq.toPartition_parts, hval1, hdesc1, firstBijectionInv_perm_val,
      Nat.add_sub_cancel]

/-- Lemma 3.8 (i):
$\max(f) = \max(\lambda(f)) + \mathrm{des}_{\mathcal{O}}(\gamma_{\mathcal{O}}(f))$. -/
theorem maxVal_firstBijection (O : LinearOrder (ColoredEntry r n))
    (hO : IsPositiveDominant O) (f : ColoredSeq r n) :
    f.maxVal = (f.toPartition O hO).maxVal + des O (toColoredPerm O f) := by
  rcases n with _ | m
  · simp
  · rw [maxVal_eq_val_last O f, PartitionLen.maxVal_eq_parts_last,
      ← toPartition_parts_add_descentPrefixCount O hO f (Fin.last m), descentPrefixCount_last]

/-- Lemma 3.8 (ii):
$|f| = |\lambda(f)| + (n \cdot \mathrm{des}_{\mathcal{O}}(\gamma_{\mathcal{O}}(f))
- \mathrm{maj}_{\mathcal{O}}(\gamma_{\mathcal{O}}(f)))$. -/
theorem weight_firstBijection (O : LinearOrder (ColoredEntry r n))
    (hO : IsPositiveDominant O) (f : ColoredSeq r n) :
    f.weight = (f.toPartition O hO).weight +
      (n * des O (toColoredPerm O f) - maj O (toColoredPerm O f)) := by
  have hsum : ∑ k : Fin n, (f ((toColoredPerm O f).perm k)).val =
      (f.toPartition O hO).weight + ∑ k : Fin n, descentPrefixCount O (toColoredPerm O f) k := by
    rw [PartitionLen.weight, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (toPartition_parts_add_descentPrefixCount O hO f k).symm
  rw [ColoredSeq.weight_def, ← Equiv.sum_comp (toColoredPerm O f).perm (fun i ↦ (f i).val), hsum,
    sum_descentPrefixCount_eq]

/-- Corollary of Lemma 3.8 (i)--(ii): $n \max(f) - |f| = (n \max(\lambda) - |\lambda|) +
\mathrm{maj}_{\mathcal{O}}(\gamma_{\mathcal{O}}(f))$. -/
theorem coWeight_firstBijection (O : LinearOrder (ColoredEntry r n))
    (hO : IsPositiveDominant O) (f : ColoredSeq r n) :
    n * f.maxVal - f.weight =
      (n * (f.toPartition O hO).maxVal - (f.toPartition O hO).weight) +
        maj O (toColoredPerm O f) := by
  have hmax := maxVal_firstBijection O hO f
  have hwt := weight_firstBijection O hO f
  have hlam : (f.toPartition O hO).weight ≤ n * (f.toPartition O hO).maxVal :=
    (f.toPartition O hO).weight_le_mul_maxVal
  have hmaj : maj O (toColoredPerm O f) ≤ n * des O (toColoredPerm O f) :=
    maj_le_mul_des O (toColoredPerm O f)
  rw [hmax, hwt, Nat.mul_add]
  omega

/-- Concrete verification of Lemma 3.8 on `witnessSeqFin6` under A-R and B-Z orderings
(Example 3.9). -/
theorem firstBijection_witness :
    let f := witnessSeqFin6
    let lamAR := f.toPartition (arLinearOrder 3 6) (isPositiveDominant_arLinearOrder 3 6)
    let lamBZ := f.toPartition (bzLinearOrder 3 6) (isPositiveDominant_bzLinearOrder 3 6)
    (List.finRange 6).map lamAR.parts = [0, 1, 2, 2, 2, 2] ∧
      (List.finRange 6).map lamBZ.parts = [0, 1, 1, 1, 1, 1] ∧
      f.maxVal = 4 ∧ f.weight = 16 ∧
      lamAR.maxVal = 2 ∧ lamAR.weight = 9 ∧
      lamBZ.maxVal = 1 ∧ lamBZ.weight = 5 := by
  intro f lamAR lamBZ
  have hγ := toColoredPerm_ar_bz_witness
  have hAR : (List.finRange 6).map lamAR.parts = [0, 1, 2, 2, 2, 2] := by
    dsimp only [lamAR, ColoredSeq.toPartition, f]
    rw [hγ.1]
    decide
  have hBZ : (List.finRange 6).map lamBZ.parts = [0, 1, 1, 1, 1, 1] := by
    dsimp only [lamBZ, ColoredSeq.toPartition, f]
    rw [hγ.2]
    decide
  have hsum_parts : ∀ lam : PartitionLen 6, lam.weight =
      lam.parts 0 + lam.parts 1 + lam.parts 2 + lam.parts 3 + lam.parts 4 + lam.parts 5 := by
    intro lam
    simp only [PartitionLen.weight, Fin.sum_univ_succ, Fin.isValue, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    change lam.parts 0 +
      (lam.parts 1 + (lam.parts 2 + (lam.parts 3 + (lam.parts 4 + lam.parts 5)))) =
      lam.parts 0 + lam.parts 1 + lam.parts 2 + lam.parts 3 + lam.parts 4 + lam.parts 5
    omega
  refine ⟨hAR, hBZ, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [PartitionLen.maxVal_eq_parts_last]
    have h5 : lamAR.parts 5 = 2 := by simpa using congrArg (fun l : List ℕ ↦ l[5]!) hAR
    exact h5
  · rw [hsum_parts]
    have h0 : lamAR.parts 0 = 0 := by simpa using congrArg (fun l : List ℕ ↦ l[0]!) hAR
    have h1 : lamAR.parts 1 = 1 := by simpa using congrArg (fun l : List ℕ ↦ l[1]!) hAR
    have h2 : lamAR.parts 2 = 2 := by simpa using congrArg (fun l : List ℕ ↦ l[2]!) hAR
    have h3 : lamAR.parts 3 = 2 := by simpa using congrArg (fun l : List ℕ ↦ l[3]!) hAR
    have h4 : lamAR.parts 4 = 2 := by simpa using congrArg (fun l : List ℕ ↦ l[4]!) hAR
    have h5 : lamAR.parts 5 = 2 := by simpa using congrArg (fun l : List ℕ ↦ l[5]!) hAR
    omega
  · rw [PartitionLen.maxVal_eq_parts_last]
    have h5 : lamBZ.parts 5 = 1 := by simpa using congrArg (fun l : List ℕ ↦ l[5]!) hBZ
    exact h5
  · rw [hsum_parts]
    have h0 : lamBZ.parts 0 = 0 := by simpa using congrArg (fun l : List ℕ ↦ l[0]!) hBZ
    have h1 : lamBZ.parts 1 = 1 := by simpa using congrArg (fun l : List ℕ ↦ l[1]!) hBZ
    have h2 : lamBZ.parts 2 = 1 := by simpa using congrArg (fun l : List ℕ ↦ l[2]!) hBZ
    have h3 : lamBZ.parts 3 = 1 := by simpa using congrArg (fun l : List ℕ ↦ l[3]!) hBZ
    have h4 : lamBZ.parts 4 = 1 := by simpa using congrArg (fun l : List ℕ ↦ l[4]!) hBZ
    have h5 : lamBZ.parts 5 = 1 := by simpa using congrArg (fun l : List ℕ ↦ l[5]!) hBZ
    omega

end FirstBijection

/-! ### Bivariate fiber generating series identity (Lemma 3.10) -/

section FiberGeneratingSeries
open MvPowerSeries

/-- Bivariate generating series $\sum_{\lambda \in \mathscr{P}_n} t^{\max(\lambda)}
q^{n \max(\lambda) - |\lambda|}$ in `MvPowerSeries (Fin 2) R` (`t = X 0`, `q = X 1`). -/
noncomputable def partitionGenSeries (R : Type*) [Semiring R] (n : ℕ) :
    MvPowerSeries (Fin 2) R :=
  fun s ↦
    ((Finset.univ.filter fun lam : {lam : PartitionLen n // lam.maxVal ≤ s 0} ↦
      lam.1.maxVal = s 0 ∧ n * lam.1.maxVal - lam.1.weight = s 1).card : R)

theorem coeff_partitionGenSeries {R : Type*} [Semiring R] (n : ℕ) (s : Fin 2 →₀ ℕ) :
    coeff s (partitionGenSeries R n) =
      ((Finset.univ.filter fun lam : {lam : PartitionLen n // lam.maxVal ≤ s 0} ↦
        lam.1.maxVal = s 0 ∧ n * lam.1.maxVal - lam.1.weight = s 1).card : R) := rfl

private lemma partitionGenSeries_zero (R : Type*) [Semiring R] :
    partitionGenSeries R 0 = 1 := by
  ext s
  by_cases hs : s = 0
  · subst hs
    rw [coeff_partitionGenSeries, coeff_one]
    simp only [↓reduceIte, Finsupp.coe_zero, Pi.zero_apply]
    have hcard : (Finset.univ.filter fun lam : {lam : PartitionLen 0 // lam.maxVal ≤ 0} ↦
        lam.1.maxVal = 0 ∧ 0 * lam.1.maxVal - lam.1.weight = 0).card = 1 := by
      refine Finset.card_eq_one.mpr ⟨⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, le_rfl⟩, ?_⟩
      ext lam
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Subtype.ext_iff, PartitionLen.ext_iff, funext_iff]
      exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ ⟨rfl, rfl⟩⟩
    rw [hcard, Nat.cast_one]
  · rw [coeff_partitionGenSeries, coeff_one]
    simp only [hs, ↓reduceIte]
    have h0 : (Finset.univ.filter fun lam : {lam : PartitionLen 0 // lam.maxVal ≤ s 0} ↦
        lam.1.maxVal = s 0 ∧ 0 * lam.1.maxVal - lam.1.weight = s 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro lam _ ⟨h0, h1⟩
      apply hs
      ext j
      fin_cases j
      · simpa using h0.symm
      · simpa using h1.symm
    rw [h0, Nat.cast_zero]

private def PartitionLen.snoc {m : ℕ} (μ : PartitionLen m) (x : ℕ)
    (hx : ∀ i : Fin m, μ.parts i ≤ x) : PartitionLen (m + 1) where
  parts := Fin.snoc μ.parts x
  monotone := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact le_rfl
      | cast j => exact absurd hab (not_le.mpr (Fin.castSucc_lt_last j))
    | cast i =>
      induction b using Fin.lastCases with
      | last => simp [hx i]
      | cast j => simpa using μ.monotone (Fin.castSucc_le_castSucc_iff.mp hab)

@[simp]
private theorem PartitionLen.snoc_castSucc {m : ℕ} (μ : PartitionLen m) (x : ℕ)
    (hx : ∀ i : Fin m, μ.parts i ≤ x) (i : Fin m) :
    (μ.snoc x hx).parts i.castSucc = μ.parts i := by
  dsimp only [PartitionLen.snoc]
  exact Fin.snoc_castSucc _ _ _

@[simp]
private theorem PartitionLen.snoc_last {m : ℕ} (μ : PartitionLen m) (x : ℕ)
    (hx : ∀ i : Fin m, μ.parts i ≤ x) :
    (μ.snoc x hx).parts (Fin.last m) = x := by
  dsimp only [PartitionLen.snoc]
  exact Fin.snoc_last _ _

private lemma partitionGenSeries_succ_mul_one_sub (R : Type*) [CommRing R] (m : ℕ) :
    partitionGenSeries R (m + 1) * (1 - (X 0 : MvPowerSeries (Fin 2) R) * X 1 ^ m) =
      partitionGenSeries R m := by
  ext s
  rw [mul_sub, mul_one, map_sub, X, X, monomial_pow, monomial_mul_monomial, one_mul, one_pow,
    Finsupp.smul_single, smul_eq_mul, mul_one, coeff_mul_monomial, coeff_partitionGenSeries]
  let S_all := Finset.univ.filter fun lam : {lam : PartitionLen (m + 1) // lam.maxVal ≤ s 0} ↦
    lam.1.maxVal = s 0 ∧ (m + 1) * lam.1.maxVal - lam.1.weight = s 1
  let S_strict := S_all.filter fun lam ↦
    lam.1.extParts (Fin.castSucc (Fin.last m)) < lam.1.parts (Fin.last m)
  let S_eq := S_all.filter fun lam ↦
    ¬ (lam.1.extParts (Fin.castSucc (Fin.last m)) < lam.1.parts (Fin.last m))
  have hsplit : (S_all.card : R) = (S_strict.card : R) + (S_eq.card : R) := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  have hbij_eq : S_eq.card =
      (Finset.univ.filter fun μ : {μ : PartitionLen m // μ.maxVal ≤ s 0} ↦
        μ.1.maxVal = s 0 ∧ m * μ.1.maxVal - μ.1.weight = s 1).card := by
    refine Finset.card_bij
      (fun lam _ ↦
        ⟨⟨fun j ↦ lam.1.parts j.castSucc,
            fun a b hab ↦ lam.1.monotone (Fin.castSucc_le_castSucc_iff.mpr hab)⟩, by
          rw [PartitionLen.maxVal_le_iff]
          intro j
          exact (lam.1.parts_le_maxVal j.castSucc).trans lam.2⟩) ?_ ?_ ?_
    · intro lam hlam
      simp only [S_eq, S_all, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hlam ⊢
      have hlast_eq : lam.1.extParts (Fin.castSucc (Fin.last m)) = lam.1.parts (Fin.last m) :=
        le_antisymm (by
          rw [← PartitionLen.extParts_succ]
          exact lam.1.monotone_extParts (Fin.castSucc_le_succ _)) hlam.2
      have hmax_m : (⟨fun j : Fin m ↦ lam.1.parts j.castSucc,
          fun a b hab ↦ lam.1.monotone (Fin.castSucc_le_castSucc_iff.mpr hab)⟩ :
          PartitionLen m).maxVal = s 0 := by
        rcases m with _ | m'
        · have h0 : lam.1.parts (Fin.last 0) = 0 := hlast_eq.symm
          have hs0 : s 0 = 0 := hlam.1.1.symm.trans (by
            rw [PartitionLen.maxVal_eq_parts_last]; exact h0)
          exact hs0.symm
        · rw [PartitionLen.maxVal_eq_parts_last]
          have hlast' : lam.1.parts (Fin.last m').castSucc =
              lam.1.extParts (Fin.castSucc (Fin.last (m' + 1))) := rfl
          rw [hlast', hlast_eq, ← PartitionLen.maxVal_eq_parts_last]
          exact hlam.1.1
      have hwt : lam.1.weight =
          (∑ j : Fin m, lam.1.parts j.castSucc) + lam.1.parts (Fin.last m) :=
        Fin.sum_univ_castSucc _
      have hco := hlam.1.2
      rw [hlam.1.1, hwt, ← PartitionLen.maxVal_eq_parts_last, hlam.1.1] at hco
      refine ⟨hmax_m, ?_⟩
      dsimp only [PartitionLen.weight]
      rw [hmax_m]
      have hmul : (m + 1) * s 0 = m * s 0 + s 0 := Nat.succ_mul m (s 0)
      omega
    · intro lam₁ hlam₁ lam₂ hlam₂ h
      simp only [S_eq, S_all, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hlam₁ hlam₂
      have hcast : ∀ j : Fin m, lam₁.1.parts j.castSucc = lam₂.1.parts j.castSucc :=
        fun j ↦ congrFun (congrArg PartitionLen.parts (congrArg Subtype.val h)) j
      have hlast1 : lam₁.1.parts (Fin.last m) = s 0 := by
        rw [← PartitionLen.maxVal_eq_parts_last]; exact hlam₁.1.1
      have hlast2 : lam₂.1.parts (Fin.last m) = s 0 := by
        rw [← PartitionLen.maxVal_eq_parts_last]; exact hlam₂.1.1
      ext i
      refine Fin.lastCases ?_ (fun j ↦ hcast j) i
      exact hlast1.trans hlast2.symm
    · intro μ hμ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ
      let lam₀ : PartitionLen (m + 1) := μ.1.snoc μ.1.maxVal (fun i ↦ μ.1.parts_le_maxVal i)
      have hmax0 : lam₀.maxVal = s 0 := by
        rw [PartitionLen.maxVal_eq_parts_last]
        simp only [lam₀, PartitionLen.snoc_last, hμ.1]
      have hwt0 : lam₀.weight = μ.1.weight + s 0 := by
        rw [PartitionLen.weight, Fin.sum_univ_castSucc]
        simp only [lam₀, PartitionLen.snoc_castSucc, PartitionLen.snoc_last, PartitionLen.weight,
          hμ.1]
      have hle_last : lam₀.extParts (Fin.castSucc (Fin.last m)) = lam₀.parts (Fin.last m) := by
        rcases m with _ | m'
        · change (0 : ℕ) = (μ.1.snoc μ.1.maxVal _).parts (Fin.last 0)
          rw [PartitionLen.snoc_last]
          exact (PartitionLen.maxVal_zero_len μ.1).symm
        · rw [PartitionLen.extParts]
          change lam₀.parts (Fin.last m').castSucc = lam₀.parts (Fin.last (m' + 1))
          rw [PartitionLen.snoc_castSucc, PartitionLen.snoc_last,
            ← PartitionLen.maxVal_eq_parts_last]
      refine ⟨⟨lam₀, hmax0.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hmax0, ?_⟩, by simp [hle_last]⟩, ?_⟩
      · dsimp only
        rw [hmax0, hwt0]
        have hco := hμ.2
        rw [hμ.1] at hco
        have hmul : (m + 1) * s 0 = m * s 0 + s 0 := Nat.succ_mul m (s 0)
        omega
      · ext j; simp [lam₀]
  have hbij_strict : (S_strict.card : R) =
      if hle : Finsupp.single 0 1 + Finsupp.single 1 m ≤ s then
        coeff (s - (Finsupp.single 0 1 + Finsupp.single 1 m)) (partitionGenSeries R (m + 1))
      else 0 := by
    split_ifs with hle
    · have h0 : 1 ≤ s 0 := by simpa using hle (0 : Fin 2)
      have hm : m ≤ s 1 := by simpa using hle (1 : Fin 2)
      have hs0 : ((s - (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) m) :
          Fin 2 →₀ ℕ)) 0 = s 0 - 1 := by simp
      have hs1 : ((s - (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) m) :
          Fin 2 →₀ ℕ)) 1 = s 1 - m := by simp
      rw [coeff_partitionGenSeries, hs0, hs1]
      congr 1
      have hmono_dec : ∀ (lam : PartitionLen (m + 1)),
          lam.extParts (Fin.castSucc (Fin.last m)) < lam.parts (Fin.last m) →
          ∀ i : Fin m, lam.parts i.castSucc ≤ lam.parts (Fin.last m) - 1 := by
        intro lam hstr i
        have hi_le : lam.parts i.castSucc ≤ lam.extParts (Fin.castSucc (Fin.last m)) := by
          rcases m with _ | m'
          · exact Fin.elim0 i
          · change lam.parts i.castSucc ≤ lam.parts (Fin.last m').castSucc
            exact lam.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
        omega
      refine Finset.card_bij
        (fun lam hlam ↦
          ⟨(⟨fun j ↦ lam.1.parts j.castSucc,
              fun a b hab ↦ lam.1.monotone (Fin.castSucc_le_castSucc_iff.mpr hab)⟩ :
              PartitionLen m).snoc (lam.1.parts (Fin.last m) - 1)
              (hmono_dec lam.1 (Finset.mem_filter.mp hlam).2), by
            rw [PartitionLen.maxVal_eq_parts_last, PartitionLen.snoc_last]
            have hmax_le : lam.1.parts (Fin.last m) ≤ s 0 := by
              rw [← PartitionLen.maxVal_eq_parts_last]; exact lam.2
            omega⟩) ?_ ?_ ?_
      · intro lam hlam
        simp only [S_strict, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hlam ⊢
        have hmax' : ((⟨fun j : Fin m ↦ lam.1.parts j.castSucc,
            fun a b hab ↦ lam.1.monotone (Fin.castSucc_le_castSucc_iff.mpr hab)⟩ :
            PartitionLen m).snoc (lam.1.parts (Fin.last m) - 1)
            (hmono_dec lam.1 hlam.2)).maxVal = s 0 - 1 := by
          rw [PartitionLen.maxVal_eq_parts_last, PartitionLen.snoc_last,
            ← PartitionLen.maxVal_eq_parts_last, hlam.1.1]
        have hwt' : ((⟨fun j : Fin m ↦ lam.1.parts j.castSucc,
            fun a b hab ↦ lam.1.monotone (Fin.castSucc_le_castSucc_iff.mpr hab)⟩ :
            PartitionLen m).snoc (lam.1.parts (Fin.last m) - 1)
            (hmono_dec lam.1 hlam.2)).weight = lam.1.weight - 1 := by
          simp only [PartitionLen.weight, Fin.sum_univ_castSucc, PartitionLen.snoc_castSucc,
            PartitionLen.snoc_last]
          have hpos_last : 1 ≤ lam.1.parts (Fin.last m) := by
            rw [← PartitionLen.maxVal_eq_parts_last, hlam.1.1]; exact h0
          omega
        refine ⟨hmax', ?_⟩
        rw [hmax', hwt']
        have hco := hlam.1.2
        have hwt_le := lam.1.weight_le_mul_maxVal
        rw [hlam.1.1] at hco hwt_le
        have hpos_last : 1 ≤ lam.1.weight := by
          have : lam.1.parts (Fin.last m) ≤ lam.1.weight :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
          rw [← PartitionLen.maxVal_eq_parts_last, hlam.1.1] at this
          omega
        have hmul : (m + 1) * s 0 = (m + 1) * (s 0 - 1) + (m + 1) := by
          have := Nat.mul_add (m + 1) (s 0 - 1) 1
          rwa [mul_one, Nat.sub_add_cancel h0] at this
        omega
      · intro lam₁ hlam₁ lam₂ hlam₂ h
        simp only [S_strict, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hlam₁ hlam₂
        have hcast : ∀ j : Fin m, lam₁.1.parts j.castSucc = lam₂.1.parts j.castSucc :=
          fun j ↦ by
            have := congrFun (congrArg PartitionLen.parts (congrArg Subtype.val h)) j.castSucc
            simpa using this
        have hlast1 : lam₁.1.parts (Fin.last m) = s 0 := by
          rw [← PartitionLen.maxVal_eq_parts_last]; exact hlam₁.1.1
        have hlast2 : lam₂.1.parts (Fin.last m) = s 0 := by
          rw [← PartitionLen.maxVal_eq_parts_last]; exact hlam₂.1.1
        ext i
        refine Fin.lastCases ?_ (fun j ↦ hcast j) i
        exact hlast1.trans hlast2.symm
      · intro μ hμ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ
        have hμ0 : μ.1.maxVal = s 0 - 1 := hμ.1
        have hμ1 : (m + 1) * μ.1.maxVal - μ.1.weight = s 1 - m := hμ.2
        let lam₀ : PartitionLen (m + 1) :=
          (⟨fun j : Fin m ↦ μ.1.parts j.castSucc,
              fun a b hab ↦ μ.1.monotone (Fin.castSucc_le_castSucc_iff.mpr hab)⟩ :
              PartitionLen m).snoc (μ.1.parts (Fin.last m) + 1)
            (fun i ↦ (μ.1.monotone (Fin.castSucc_lt_last i).le).trans (Nat.le_succ _))
        have hmax0 : lam₀.maxVal = s 0 := by
          rw [PartitionLen.maxVal_eq_parts_last, PartitionLen.snoc_last,
            ← PartitionLen.maxVal_eq_parts_last, hμ0]
          exact Nat.sub_add_cancel h0
        have hwt0 : lam₀.weight = μ.1.weight + 1 := by
          simp only [lam₀, PartitionLen.weight, Fin.sum_univ_castSucc, PartitionLen.snoc_castSucc,
            PartitionLen.snoc_last]
          omega
        have hstrict0 : lam₀.extParts (Fin.castSucc (Fin.last m)) < lam₀.parts (Fin.last m) := by
          rcases m with _ | m'
          · change (0 : ℕ) < μ.1.parts (Fin.last 0) + 1
            exact Nat.zero_lt_succ _
          · rw [PartitionLen.extParts]
            change lam₀.parts (Fin.last m').castSucc < lam₀.parts (Fin.last (m' + 1))
            rw [PartitionLen.snoc_castSucc, PartitionLen.snoc_last]
            exact Nat.lt_succ_of_le (μ.1.monotone (Fin.castSucc_lt_last _).le)
        refine ⟨⟨lam₀, hmax0.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hmax0, ?_⟩, hstrict0⟩, ?_⟩
        · dsimp only
          rw [hmax0, hwt0]
          have hwt_le := μ.1.weight_le_mul_maxVal
          rw [hμ0] at hμ1 hwt_le
          have hmul : (m + 1) * s 0 = (m + 1) * (s 0 - 1) + (m + 1) := by
            have := Nat.mul_add (m + 1) (s 0 - 1) 1
            rwa [mul_one, Nat.sub_add_cancel h0] at this
          omega
        · ext i
          induction i using Fin.lastCases with
          | last => simp [lam₀]
          | cast j => simp [lam₀]
    · have h0 : S_strict.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro lam hlam hstr
        simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hlam
        apply hle
        have hlast_s0 : lam.1.parts (Fin.last m) = s 0 := by
          rw [← PartitionLen.maxVal_eq_parts_last]; exact hlam.1
        have hpos_s0 : 1 ≤ s 0 := by omega
        have hm_s1 : m ≤ s 1 := by
          have hwt : lam.1.weight =
              (∑ j : Fin m, lam.1.parts j.castSucc) + lam.1.parts (Fin.last m) :=
            Fin.sum_univ_castSucc _
          have hsum_le : ∑ j : Fin m, lam.1.parts j.castSucc ≤
              m * lam.1.extParts (Fin.castSucc (Fin.last m)) := by
            rcases m with _ | m'
            · simp
            · calc
                ∑ j : Fin (m' + 1), lam.1.parts j.castSucc
                    ≤ ∑ _j : Fin (m' + 1), lam.1.parts (Fin.last m').castSucc :=
                      Finset.sum_le_sum fun j _ ↦
                        lam.1.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
                _ = (m' + 1) * lam.1.extParts (Fin.castSucc (Fin.last (m' + 1))) := by simp; rfl
          have hco := hlam.2
          rw [hlam.1] at hco
          have hmul : (m + 1) * s 0 = m * s 0 + s 0 := Nat.succ_mul m (s 0)
          have hmul2 : m * (lam.1.extParts (Fin.castSucc (Fin.last m)) + 1) ≤ m * s 0 :=
            Nat.mul_le_mul_left m (by omega)
          have hmul3 : m * (lam.1.extParts (Fin.castSucc (Fin.last m)) + 1) =
              m * lam.1.extParts (Fin.castSucc (Fin.last m)) + m :=
            Nat.mul_succ m _
          omega
        intro j
        fin_cases j <;> simp [hpos_s0, hm_s1]
      simp [h0]
  rw [hsplit, hbij_strict, hbij_eq]
  split_ifs with hle <;> simp [coeff_partitionGenSeries]

/-- Cleared-denominator identity $\left(\sum_{\lambda \in \mathscr{P}_n} t^{\max(\lambda)}
q^{n \max(\lambda) - |\lambda|}\right) \prod_{i = 0}^{n - 1} (1 - t q^i) = 1$ in
`MvPowerSeries (Fin 2) R`. -/
theorem partitionGenSeries_mul_prod_one_sub (R : Type*) [CommRing R] (n : ℕ) :
    partitionGenSeries R n * ∏ i ∈ Finset.range n, (1 - (X 0 : MvPowerSeries (Fin 2) R) * X 1 ^ i) =
      1 := by
  induction n with
  | zero => simp [partitionGenSeries_zero]
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range m, _), ← mul_assoc,
      partitionGenSeries_succ_mul_one_sub, ih]

/-- Fiber generating series $\sum_{f \in \mathbb{N}_0^{r, n},\, \gamma_{\mathcal{O}}(f) = \eta}
t^{\max(f)} q^{\max(f) \cdot n - |f|}$ in `MvPowerSeries (Fin 2) R` (`t = X 0`, `q = X 1`). -/
noncomputable def fiberSeries (R : Type*) [Semiring R] {r n : ℕ}
    (O : LinearOrder (ColoredEntry r n)) (η : ColoredPerm r n) :
    MvPowerSeries (Fin 2) R :=
  fun s ↦
    ((Finset.univ.filter fun f : {f : ColoredSeq r n // f.maxVal ≤ s 0} ↦
      toColoredPerm O f.1 = η ∧ f.1.maxVal = s 0 ∧ n * f.1.maxVal - f.1.weight = s 1).card : R)

/-- Coefficient formula for `fiberSeries`. -/
@[simp, grind =]
theorem coeff_fiberSeries (R : Type*) [Semiring R] {r n : ℕ}
    (O : LinearOrder (ColoredEntry r n)) (η : ColoredPerm r n) (s : Fin 2 →₀ ℕ) :
    coeff s (fiberSeries R O η) =
      ((Finset.univ.filter fun f : {f : ColoredSeq r n // f.maxVal ≤ s 0} ↦
        toColoredPerm O f.1 = η ∧ f.1.maxVal = s 0 ∧ n * f.1.maxVal - f.1.weight = s 1).card : R) :=
  rfl

/-- Fiber generating series equals $t^{\mathrm{des}_{\mathcal{O}}(\eta)}
q^{\mathrm{maj}_{\mathcal{O}}(\eta)} \cdot \mathrm{partitionGenSeries}\ R\ n$ (Lemma 3.10). -/
theorem fiberSeries_eq_monomial_mul_partitionGenSeries (R : Type*) [CommSemiring R]
    {r n : ℕ} [NeZero r] {O : LinearOrder (ColoredEntry r n)} (hO : IsPositiveDominant O)
    (η : ColoredPerm r n) :
    fiberSeries R O η =
      (X 0 : MvPowerSeries (Fin 2) R) ^ des O η * X 1 ^ maj O η * partitionGenSeries R n := by
  ext s
  rw [X, X, monomial_pow, monomial_pow, monomial_mul_monomial, one_pow, one_pow, one_mul,
    coeff_monomial_mul]
  split_ifs with hle
  · have h0 : des O η ≤ s 0 := by simpa using hle (0 : Fin 2)
    have h1 : maj O η ≤ s 1 := by simpa using hle (1 : Fin 2)
    have hs0 : ((s - (des O η • Finsupp.single (0 : Fin 2) 1 +
        maj O η • Finsupp.single (1 : Fin 2) 1) : Fin 2 →₀ ℕ)) 0 = s 0 - des O η := by simp
    have hs1 : ((s - (des O η • Finsupp.single (0 : Fin 2) 1 +
        maj O η • Finsupp.single (1 : Fin 2) 1) : Fin 2 →₀ ℕ)) 1 = s 1 - maj O η := by simp
    rw [one_mul, coeff_partitionGenSeries, hs0, hs1]
    change ((Finset.univ.filter fun f : {f : ColoredSeq r n // f.maxVal ≤ s 0} ↦
      toColoredPerm O f.1 = η ∧ f.1.maxVal = s 0 ∧ n * f.1.maxVal - f.1.weight = s 1).card : R) = _
    congr 1
    refine Finset.card_bij
      (fun f hf ↦
        ⟨f.1.toPartition O hO, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          have hmax := maxVal_firstBijection O hO f.1
          rw [hf.1, hf.2.1] at hmax
          omega⟩) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have hmax := maxVal_firstBijection O hO f.1
      have hco := coWeight_firstBijection O hO f.1
      rw [hf.1, hf.2.1] at hmax
      rw [hf.1, hf.2.2] at hco
      exact ⟨by omega, by omega⟩
    · intro f₁ hf₁ f₂ hf₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      have heq_pair : firstBijection O hO f₁.1 = firstBijection O hO f₂.1 :=
        Prod.ext (hf₁.1.trans hf₂.1.symm) (congrArg Subtype.val h)
      exact Subtype.ext ((firstBijection O hO).injective heq_pair)
    · intro lam hlam
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlam
      let f₀ : ColoredSeq r n := (firstBijection O hO).symm (η, lam.1)
      have hpair : (toColoredPerm O f₀, f₀.toPartition O hO) = (η, lam.1) :=
        (firstBijection O hO).apply_symm_apply (η, lam.1)
      have hγ : toColoredPerm O f₀ = η := congrArg Prod.fst hpair
      have hpt : f₀.toPartition O hO = lam.1 := congrArg Prod.snd hpair
      have hmax0 : f₀.maxVal = s 0 := by
        rw [maxVal_firstBijection O hO f₀, hγ, hpt, hlam.1]
        exact Nat.sub_add_cancel h0
      have hco0 : n * f₀.maxVal - f₀.weight = s 1 := by
        rw [coWeight_firstBijection O hO f₀, hγ, hpt, hlam.2]
        exact Nat.sub_add_cancel h1
      refine ⟨⟨f₀, hmax0.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ, hmax0, hco0⟩, ?_⟩
      exact Subtype.ext hpt
  · change ((Finset.univ.filter fun f : {f : ColoredSeq r n // f.maxVal ≤ s 0} ↦
      toColoredPerm O f.1 = η ∧ f.1.maxVal = s 0 ∧ n * f.1.maxVal - f.1.weight = s 1).card : R) = 0
    suffices h0 : (Finset.univ.filter fun f : {f : ColoredSeq r n // f.maxVal ≤ s 0} ↦
        toColoredPerm O f.1 = η ∧ f.1.maxVal = s 0 ∧ n * f.1.maxVal - f.1.weight = s 1).card = 0 by
      rw [h0, Nat.cast_zero]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ hf
    apply hle
    have hmax := maxVal_firstBijection O hO f.1
    have hco := coWeight_firstBijection O hO f.1
    rw [hf.1, hf.2.1] at hmax
    rw [hf.1, hf.2.2] at hco
    intro j
    fin_cases j <;> simp [hmax, hco]

/-- Lemma 3.10, cleared-denominator identity
in `MvPowerSeries (Fin 2) R`. -/
theorem fiberSeries_mul_prod_one_sub (R : Type*) [CommRing R] {r n : ℕ} [NeZero r]
    {O : LinearOrder (ColoredEntry r n)} (hO : IsPositiveDominant O) (η : ColoredPerm r n) :
    fiberSeries R O η *
        ∏ i ∈ Finset.range n, (1 - (X 0 : MvPowerSeries (Fin 2) R) * X 1 ^ i) =
      X 0 ^ des O η * X 1 ^ maj O η := by
  rw [fiberSeries_eq_monomial_mul_partitionGenSeries R hO η, mul_assoc,
    partitionGenSeries_mul_prod_one_sub R n, mul_one]

/-- Invertibility of $\prod_{i = 0}^{n - 1} (1 - t q^i)$ in `MvPowerSeries (Fin 2) R`. -/
theorem isUnit_prod_one_sub (R : Type*) [CommRing R] (n : ℕ) :
    IsUnit (∏ i ∈ Finset.range n, (1 - (X 0 : MvPowerSeries (Fin 2) R) * X 1 ^ i)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    refine ih.mul ?_
    let φ : MvPowerSeries (Fin 2) R := 1 - X 0 * X 1 ^ m
    have hφ : constantCoeff φ = (1 : Rˣ) := by simp [φ]
    exact ⟨⟨φ, MvPowerSeries.invOfUnit φ 1, MvPowerSeries.mul_invOfUnit φ 1 hφ,
      MvPowerSeries.invOfUnit_mul φ 1 hφ⟩, rfl⟩

/-- Lemma 3.10, fraction form in `MvPowerSeries (Fin 2) R`:
$\sum_{\gamma_{\mathcal{O}}(f) = \eta} t^{\max(f)} q^{\max(f) \cdot n - |f|} =
t^{\mathrm{des}_{\mathcal{O}}(\eta)} q^{\mathrm{maj}_{\mathcal{O}}(\eta)} \cdot
\left(\prod_{i = 0}^{n - 1} (1 - t q^i)\right)^{-1}$. -/
theorem fiberSeries_eq_mul_inv (R : Type*) [CommRing R] {r n : ℕ} [NeZero r]
    {O : LinearOrder (ColoredEntry r n)} (hO : IsPositiveDominant O) (η : ColoredPerm r n) :
    fiberSeries R O η =
      (X 0 ^ des O η * X 1 ^ maj O η) *
        (isUnit_prod_one_sub R n).unit⁻¹.val := by
  have h := fiberSeries_mul_prod_one_sub R hO η
  calc
    fiberSeries R O η =
        (fiberSeries R O η * ∏ i ∈ Finset.range n, (1 - X 0 * X 1 ^ i)) *
          (isUnit_prod_one_sub R n).unit⁻¹.val := by
      rw [mul_assoc, (isUnit_prod_one_sub R n).mul_val_inv, mul_one]
    _ = (X 0 ^ des O η * X 1 ^ maj O η) * (isUnit_prod_one_sub R n).unit⁻¹.val := by rw [h]

end FiberGeneratingSeries

end Papers.arxiv_2408_13941
