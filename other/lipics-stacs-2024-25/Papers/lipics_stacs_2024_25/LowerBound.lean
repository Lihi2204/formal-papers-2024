module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tameem Choudhury and Karteek Sreenivasaiah,
   "Depth-3 Circuit Lower Bounds for $k$-OV", lipics-stacs-2024-25, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2024.25. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2024_25.Hypergraph
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Depth-3 Lower Bounds for $k$-OV via Finite Limits

This module formalizes Section 3 of "Depth-3 Circuit Lower Bounds for $k$-OV"
(`lipics-stacs-2024-25`), proving Theorems 1, 2, 17, 25 and Corollary 18:

* **Section 3.1 (Maxterms of $k\text{-}\mathrm{Int}_{n,d}$):** `OrderedPartition`, `mkMaxterm`,
  `permMaxterms` ($\mathcal{N}_{\mathcal{P}}^{n,k,d}$, Definition 11), proof that each
  permutation-maxterm is a maximal $0$-input (`mkMaxterm_isMaximalZeroInput`), and the exact
  cardinality $|\mathcal{N}_{\mathcal{P}}^{n,k,d}| = k!\,n^k$ (`card_permMaxterms`).
* **Section 3.2 (Support Graph):** `SupportVertex`, `supportEdge`, `supportGraph`, **Lemma 15**
  (`supportGraph_tuple_eq_of_share`, `supportGraph_tuple_coDisjoint_of_ne`), and **Lemma 16**
  (`pairwise_coDisjoint_of_disjoint_supportGraph`).
* **Section 3.3 (Warm-up $2\text{-}\mathrm{Int}_{n,d}$):** **Theorem 17** and **Corollary 18**
  (direct Kőnig-based $2 n^2 / t^2$ lower bound).
* **Section 3.4 (General $k\text{-}\mathrm{Int}_{n,d}$ & $k\text{-}\mathrm{OV}_{n,d}$):**
  **Lemma 23** (`exists_upperTLimit_of_permMaxterms`), **Theorem 25** (`andOrGen_kInt_lowerBound`,
  `andOrAnd_kInt_lowerBound`), **Theorem 1** (`orAndOr_kOV_lowerBound`,
  `cnfList_kOV_lowerBound`), and **Theorem 2** (`orAndGen_kOV_lowerBound`).
  For $k = 1$, we also prove the sharp bound $n \le s t$ and record the counterexample witness
  `theorem25_counterexample_k_one` showing that the factor $2$ requires $k \ge 2$ (standing
  assumption of Section 3.1–3.2).
-/

public section

namespace Papers.lipics_stacs_2024_25

open Finset Cslib.Logic.PL

/-! ### Section 3.1: Ordered Partitions and Permutation-Maxterms -/

section Maxterms

/-- An ordered partition $\mathcal{P} = (P_1, \dots, P_k)$ of `[d]` into `k` non-empty parts. -/
structure OrderedPartition (k d : ℕ) where
  /-- The `k` parts of the partition. -/
  parts : Fin k → Finset (Fin d)
  /-- Each part is non-empty. -/
  nonempty : ∀ i : Fin k, (parts i).Nonempty
  /-- Distinct parts are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (parts i) (parts j)
  /-- The parts cover all of `Fin d`. -/
  cover : (Finset.univ : Finset (Fin k)).biUnion parts = Finset.univ

namespace OrderedPartition

/-- Every coordinate `l : Fin d` lies in a unique part of `P`. -/
theorem exists_unique_part {k d : ℕ} (P : OrderedPartition k d) (l : Fin d) :
    ∃! i : Fin k, l ∈ P.parts i := by
  have hl : l ∈ (Finset.univ : Finset (Fin k)).biUnion P.parts := by
    rw [P.cover]
    exact Finset.mem_univ l
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hl
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hji
  exact Finset.disjoint_left.mp (P.disjoint hji) hj hi

/-- Permute the parts of `P` by `σ : Equiv.Perm (Fin k)`: `(P.permute σ).parts i = P.parts (σ i)`.
-/
def permute {k d : ℕ} (P : OrderedPartition k d) (σ : Equiv.Perm (Fin k)) :
    OrderedPartition k d where
  parts i := P.parts (σ i)
  nonempty i := P.nonempty (σ i)
  disjoint i j hij := P.disjoint (σ.injective.ne hij)
  cover := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨i, hi, -⟩ := P.exists_unique_part l
      exact ⟨σ.symm i, by simpa using hi⟩

/-- Canonical ordered partition of `[d]` into `k` non-empty parts when `1 ≤ k ≤ d`:
the first `k - 1` parts are singletons `{i}`, and the last part is `{k - 1, ..., d - 1}`. -/
def canonical (k d : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) : OrderedPartition k d where
  parts i :=
    if i.val + 1 < k then {⟨i.val, lt_of_lt_of_le i.isLt hkd⟩}
    else Finset.univ.filter fun l : Fin d => k - 1 ≤ l.val
  nonempty i := by
    by_cases h : i.val + 1 < k
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact ⟨⟨k - 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; exact Nat.le_refl _⟩⟩
  disjoint i j hij := by
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hli hlj
    by_cases hi : i.val + 1 < k <;> by_cases hj : j.val + 1 < k
    · simp only [hi, hj, ↓reduceIte, Finset.mem_singleton] at hli hlj
      have hval : i.val = j.val := congrArg (Fin.val : Fin d → ℕ) (hli.symm.trans hlj)
      exact hij (Fin.ext hval)
    · simp only [hi, hj, ↓reduceIte, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hli hlj
      rw [hli] at hlj
      dsimp at hlj
      omega
    · simp only [hi, hj, ↓reduceIte, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hli hlj
      rw [hlj] at hli
      dsimp at hli
      omega
    · apply hij
      ext
      omega
  cover := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hl : l.val + 1 < k
    · refine ⟨⟨l.val, by omega⟩, ?_⟩
      simp [hl]
    · refine ⟨⟨k - 1, by omega⟩, ?_⟩
      have hnot : ¬ (k - 1 + 1 < k) := by omega
      simp only [hnot, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      omega

end OrderedPartition

/-- Construct the maxterm $N$ with support `((idx 1, ..., idx k), P)`: every vector other than
`idx i` in tuple `i` is all-`true`, while `idx i` is `false` on `P.parts i` and `true` elsewhere.
-/
@[expose] def mkMaxterm {k n d : ℕ} (idx : Fin k → Fin n) (P : OrderedPartition k d) :
    KOVVar k n d → Bool :=
  fun (i, j, l) => !(decide (j = idx i ∧ l ∈ P.parts i))

/-- Value of `mkMaxterm` at `(i, j, l)` is `false` iff `j = idx i` and `l ∈ P.parts i`. -/
@[simp] theorem mkMaxterm_eq_false_iff {k n d : ℕ} (idx : Fin k → Fin n)
    (P : OrderedPartition k d) (i : Fin k) (j : Fin n) (l : Fin d) :
    mkMaxterm idx P (i, j, l) = false ↔ j = idx i ∧ l ∈ P.parts i := by
  simp [mkMaxterm]

/-- Value of `mkMaxterm` at `(i, j, l)` is `true` iff `j ≠ idx i` or `l ∉ P.parts i`. -/
@[simp] theorem mkMaxterm_eq_true_iff {k n d : ℕ} (idx : Fin k → Fin n)
    (P : OrderedPartition k d) (i : Fin k) (j : Fin n) (l : Fin d) :
    mkMaxterm idx P (i, j, l) = true ↔ j ≠ idx i ∨ l ∉ P.parts i := by
  simp [mkMaxterm]

/-- Every `mkMaxterm idx P` is a maximal $0$-input (maxterm) of $k\text{-}\mathrm{Int}_{n,d}$. -/
theorem mkMaxterm_isMaximalZeroInput {k n d : ℕ} (idx : Fin k → Fin n)
    (P : OrderedPartition k d) :
    IsMaximalZeroInput (kInt k n d) (mkMaxterm idx P) := by
  refine ⟨?_, ?_⟩
  · rw [kInt_eq_false_iff]
    refine ⟨idx, fun l => ?_⟩
    obtain ⟨i, hi, -⟩ := P.exists_unique_part l
    exact ⟨i, (mkMaxterm_eq_false_iff idx P i (idx i) l).mpr ⟨rfl, hi⟩⟩
  · intro y hy
    obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp hy
    have hdiff : ∃ v : KOVVar k n d, mkMaxterm idx P v = false ∧ y v = true := by
      by_contra hno
      push Not at hno
      apply hne
      funext v
      have h1 := hle v
      cases hm : mkMaxterm idx P v
      · cases hyv : y v
        · rfl
        · exact absurd hyv (hno v hm)
      · exact (Bool.eq_true_of_true_le (hm ▸ h1)).symm
    obtain ⟨⟨i₀, j₀, l₀⟩, hmf, hyt⟩ := hdiff
    rw [mkMaxterm_eq_false_iff] at hmf
    obtain ⟨rfl, hl₀⟩ := hmf
    rw [kInt_eq_true_iff]
    intro a
    by_cases ha : a = idx
    · subst ha
      refine ⟨l₀, fun i => ?_⟩
      by_cases hi : i = i₀
      · subst hi
        exact hyt
      · have hlnotin : l₀ ∉ P.parts i := fun hli =>
          Finset.disjoint_left.mp (P.disjoint hi) hli hl₀
        have hmtrue : mkMaxterm a P (i, a i, l₀) = true :=
          (mkMaxterm_eq_true_iff a P i (a i) l₀).mpr (.inr hlnotin)
        exact Bool.eq_true_of_true_le (hmtrue ▸ hle (i, a i, l₀))
    · have hex : ∃ i₁ : Fin k, a i₁ ≠ idx i₁ := by
        by_contra hall
        push Not at hall
        exact ha (funext hall)
      obtain ⟨i₁, hi₁⟩ := hex
      obtain ⟨l₁, hl₁⟩ := P.nonempty i₁
      refine ⟨l₁, fun i => ?_⟩
      by_cases hi : i = i₁
      · subst hi
        have hmtrue : mkMaxterm idx P (i, a i, l₁) = true :=
          (mkMaxterm_eq_true_iff idx P i (a i) l₁).mpr (.inl hi₁)
        exact Bool.eq_true_of_true_le (hmtrue ▸ hle (i, a i, l₁))
      · have hlnotin : l₁ ∉ P.parts i := fun hli =>
          Finset.disjoint_left.mp (P.disjoint hi) hli hl₁
        have hmtrue : mkMaxterm idx P (i, a i, l₁) = true :=
          (mkMaxterm_eq_true_iff idx P i (a i) l₁).mpr (.inr hlnotin)
        exact Bool.eq_true_of_true_le (hmtrue ▸ hle (i, a i, l₁))

/-- Injectivity of the permutation-maxterm encoding `(idx, σ) ↦ mkMaxterm idx (P.permute σ)`. -/
theorem mkMaxterm_permute_injective {k n d : ℕ} (P : OrderedPartition k d) :
    Function.Injective (fun p : (Fin k → Fin n) × Equiv.Perm (Fin k) =>
      mkMaxterm p.1 (P.permute p.2)) := by
  rintro ⟨idx₁, σ₁⟩ ⟨idx₂, σ₂⟩ heq
  have hidx : idx₁ = idx₂ := by
    funext i
    obtain ⟨l, hl⟩ := P.nonempty (σ₁ i)
    have hval := congrFun heq (i, idx₁ i, l)
    change mkMaxterm idx₁ (P.permute σ₁) (i, idx₁ i, l) =
      mkMaxterm idx₂ (P.permute σ₂) (i, idx₁ i, l) at hval
    have hfalse : mkMaxterm idx₁ (P.permute σ₁) (i, idx₁ i, l) = false :=
      (mkMaxterm_eq_false_iff idx₁ (P.permute σ₁) i (idx₁ i) l).mpr ⟨rfl, hl⟩
    rw [hfalse] at hval
    exact ((mkMaxterm_eq_false_iff idx₂ (P.permute σ₂) i (idx₁ i) l).mp hval.symm).1
  subst hidx
  have hσ : σ₁ = σ₂ := Equiv.ext fun i => by
    obtain ⟨l, hl⟩ := P.nonempty (σ₁ i)
    have hval := congrFun heq (i, idx₁ i, l)
    change mkMaxterm idx₁ (P.permute σ₁) (i, idx₁ i, l) =
      mkMaxterm idx₁ (P.permute σ₂) (i, idx₁ i, l) at hval
    have hfalse : mkMaxterm idx₁ (P.permute σ₁) (i, idx₁ i, l) = false :=
      (mkMaxterm_eq_false_iff idx₁ (P.permute σ₁) i (idx₁ i) l).mpr ⟨rfl, hl⟩
    rw [hfalse] at hval
    have hl₂ : l ∈ P.parts (σ₂ i) :=
      ((mkMaxterm_eq_false_iff idx₁ (P.permute σ₂) i (idx₁ i) l).mp hval.symm).2
    by_contra hne
    exact Finset.disjoint_left.mp (P.disjoint hne) hl hl₂
  subst hσ
  rfl

/-- **Definition 11 (Permutation-maxterms $\mathcal{N}_{\mathcal{P}}^{n,k,d}$).** The finite set
of all maxterms obtained by varying vector indices `idx : Fin k → Fin n` and permuting the
parts of a fixed ordered partition `P` by `σ : Equiv.Perm (Fin k)`. -/
@[expose] def permMaxterms {k d : ℕ} (P : OrderedPartition k d) (n : ℕ) :
    Finset (KOVVar k n d → Bool) :=
  Finset.univ.image fun p : (Fin k → Fin n) × Equiv.Perm (Fin k) =>
    mkMaxterm p.1 (P.permute p.2)

/-- Every element of `permMaxterms P n` is a maximal $0$-input of `kInt k n d`. -/
theorem permMaxterms_isMaximalZeroInput {k n d : ℕ} (P : OrderedPartition k d)
    {x : KOVVar k n d → Bool} (hx : x ∈ permMaxterms P n) :
    IsMaximalZeroInput (kInt k n d) x := by
  obtain ⟨⟨idx, σ⟩, -, rfl⟩ := Finset.mem_image.mp hx
  exact mkMaxterm_isMaximalZeroInput idx (P.permute σ)

/-- Every element of `permMaxterms P n` evaluates `kInt k n d` to `false`. -/
theorem kInt_eq_false_of_mem_permMaxterms {k n d : ℕ} (P : OrderedPartition k d)
    {x : KOVVar k n d → Bool} (hx : x ∈ permMaxterms P n) :
    kInt k n d x = false :=
  (permMaxterms_isMaximalZeroInput P hx).1

/-- Exact cardinality $|\mathcal{N}_{\mathcal{P}}^{n,k,d}| = k!\,n^k$. -/
theorem card_permMaxterms {k d : ℕ} (P : OrderedPartition k d) (n : ℕ) :
    (permMaxterms P n).card = k.factorial * n ^ k := by
  unfold permMaxterms
  rw [Finset.card_image_of_injective _ (mkMaxterm_permute_injective P)]
  simp [Fintype.card_perm, mul_comm]

end Maxterms

/-! ### Section 3.2: Support Graph and Co-disjointness -/

section SupportGraph

/-- Vertex set of each part $V_i$ of the support graph: pairs `(j, b) : Fin n × Fin k`. -/
abbrev SupportVertex (n k : ℕ) : Type := Fin n × Fin k

/-- The hyperedge `(v_1^{idx 1, σ 1}, ..., v_k^{idx k, σ k})` associated to a support
`(idx, σ)`. -/
@[expose] def supportEdge {k n : ℕ} (idx : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    Fin k → SupportVertex n k :=
  fun i => (idx i, σ i)

/-- **Lemma 15 (Part 1).** If the hyperedges of `mkMaxterm idx₁ (P.permute σ₁)` and
`mkMaxterm idx₂ (P.permute σ₂)` share a vertex in part `i`, then their `i`-th tuples of vectors
are identical. -/
theorem supportGraph_tuple_eq_of_share {k n d : ℕ} (P : OrderedPartition k d)
    {idx₁ idx₂ : Fin k → Fin n} {σ₁ σ₂ : Equiv.Perm (Fin k)} {i : Fin k}
    (hshare : supportEdge idx₁ σ₁ i = supportEdge idx₂ σ₂ i) :
    ∀ (j : Fin n) (l : Fin d),
      mkMaxterm idx₁ (P.permute σ₁) (i, j, l) = mkMaxterm idx₂ (P.permute σ₂) (i, j, l) := by
  have h1 : idx₁ i = idx₂ i := congrArg Prod.fst hshare
  have h2 : σ₁ i = σ₂ i := congrArg Prod.snd hshare
  intro j l
  dsimp only [mkMaxterm, OrderedPartition.permute]
  exact congrArg Bool.not (decide_eq_decide.mpr (by rw [h1, h2]))

/-- **Lemma 15 (Part 2).** If the hyperedges of `mkMaxterm idx₁ (P.permute σ₁)` and
`mkMaxterm idx₂ (P.permute σ₂)` use different vertices in part `i`, then their `i`-th tuples of
vectors are co-disjoint. -/
theorem supportGraph_tuple_coDisjoint_of_ne {k n d : ℕ} (P : OrderedPartition k d)
    {idx₁ idx₂ : Fin k → Fin n} {σ₁ σ₂ : Equiv.Perm (Fin k)} {i : Fin k}
    (hne : supportEdge idx₁ σ₁ i ≠ supportEdge idx₂ σ₂ i) :
    IsCoDisjoint
      (fun p : Fin n × Fin d => mkMaxterm idx₁ (P.permute σ₁) (i, p.1, p.2))
      (fun p : Fin n × Fin d => mkMaxterm idx₂ (P.permute σ₂) (i, p.1, p.2)) := by
  rintro ⟨j, l⟩
  by_cases hidx : idx₁ i = idx₂ i
  · have hσ : σ₁ i ≠ σ₂ i := fun hs => hne (Prod.ext hidx hs)
    by_cases hl : l ∈ P.parts (σ₁ i)
    · right
      rw [mkMaxterm_eq_true_iff]
      right
      exact fun hl2 => Finset.disjoint_left.mp (P.disjoint hσ) hl hl2
    · left
      rw [mkMaxterm_eq_true_iff]
      right
      exact hl
  · by_cases hj : j = idx₁ i
    · right
      rw [mkMaxterm_eq_true_iff]
      left
      exact fun hj2 => hidx (hj.symm.trans hj2)
    · left
      rw [mkMaxterm_eq_true_iff]
      left
      exact hj

/-- **Lemma 16.** If the hyperedges corresponding to a set of permutation-maxterms are pairwise
vertex-disjoint, then the maxterms themselves are pairwise co-disjoint across all coordinates. -/
theorem pairwise_coDisjoint_of_disjoint_support {k n d : ℕ} (P : OrderedPartition k d)
    (S : Finset ((Fin k → Fin n) × Equiv.Perm (Fin k)))
    (hdisj : PairwiseVertexDisjoint (S.image fun p => supportEdge p.1 p.2)) :
    ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
      IsCoDisjoint (mkMaxterm p₁.1 (P.permute p₁.2)) (mkMaxterm p₂.1 (P.permute p₂.2)) := by
  intro ⟨idx₁, σ₁⟩ hp₁ ⟨idx₂, σ₂⟩ hp₂ hne ⟨i, j, l⟩
  have hedge_ne : supportEdge idx₁ σ₁ ≠ supportEdge idx₂ σ₂ := by
    intro heq
    apply hne
    exact Prod.ext (funext fun r => congrArg Prod.fst (congrFun heq r))
      (Equiv.ext fun r => congrArg Prod.snd (congrFun heq r))
  have hvi : supportEdge idx₁ σ₁ i ≠ supportEdge idx₂ σ₂ i :=
    hdisj _ (Finset.mem_image_of_mem _ hp₁) _ (Finset.mem_image_of_mem _ hp₂) hedge_ne i
  exact supportGraph_tuple_coDisjoint_of_ne P hvi (j, l)

end SupportGraph

/-! ### Section 3.4: Upper $t$-Limits from Hypergraph Sunflowers (Lemma 23) -/

section UpperTLimits

/-- **Lemma 23.** Let $k \ge 2$, $d \ge k$, $t \ge 1$, and $\mathcal{P}$ be an ordered partition
of `[d]` into $k$ non-empty parts. If $\mathcal{M} \subseteq \mathcal{N}_{\mathcal{P}}^{n,k,d}$
has $|\mathcal{M}| > k! t^k / 2$, then there exists a $1$-input $y$ of $k\text{-}\mathrm{Int}_{n,d}$
that is an upper $t$-limit for $\mathcal{M}$. -/
theorem exists_upperTLimit_of_permMaxterms {k n d t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (P : OrderedPartition k d) (M : Finset (KOVVar k n d → Bool))
    (hMsub : M ⊆ permMaxterms P n) (hMcard : k.factorial * t ^ k / 2 < M.card) :
    ∃ y : KOVVar k n d → Bool, kInt k n d y = true ∧ IsUpperTLimit t (M : Set _) y := by
  classical
  -- Pull back `M` to a set of supports `S_supp` of the same cardinality.
  let enc : (Fin k → Fin n) × Equiv.Perm (Fin k) → (KOVVar k n d → Bool) :=
    fun p => mkMaxterm p.1 (P.permute p.2)
  have henc_inj : Function.Injective enc := mkMaxterm_permute_injective P
  let S_supp : Finset ((Fin k → Fin n) × Equiv.Perm (Fin k)) :=
    Finset.univ.filter fun p => enc p ∈ M
  have hS_img : S_supp.image enc = M := by
    ext x
    simp only [Finset.mem_image, S_supp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hx
      have hx' : x ∈ permMaxterms P n := hMsub hx
      simp only [permMaxterms, Finset.mem_image, Finset.mem_univ, true_and] at hx'
      obtain ⟨p, rfl⟩ := hx'
      exact ⟨p, hx, rfl⟩
  have hScard : S_supp.card = M.card := by
    rw [← hS_img]
    exact (Finset.card_image_of_injective _ henc_inj).symm
  -- Build the support graph `E` on `Fin k → SupportVertex n k`.
  let toEdge : ((Fin k → Fin n) × Equiv.Perm (Fin k)) → (Fin k → SupportVertex n k) :=
    fun p => supportEdge p.1 p.2
  have htoEdge_inj : Function.Injective toEdge := by
    intro ⟨idx₁, σ₁⟩ ⟨idx₂, σ₂⟩ heq
    exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun heq i))
      (Equiv.ext fun i => congrArg Prod.snd (congrFun heq i))
  let E : Finset (Fin k → SupportVertex n k) := S_supp.image toEdge
  have hEcard : k.factorial * t ^ k / 2 < E.card := by
    rw [Finset.card_image_of_injective _ htoEdge_inj, hScard]
    exact hMcard
  -- Apply Lemma 21 (k-partite hypergraph sunflower lemma).
  obtain ⟨E', hE'E, hE'card, hE'sun⟩ := exists_kPartite_sunflower hk ht E hEcard
  let S' : Finset ((Fin k → Fin n) × Equiv.Perm (Fin k)) :=
    S_supp.filter fun p => toEdge p ∈ E'
  have hS'img : S'.image toEdge = E' := by
    ext e
    simp only [Finset.mem_image, S', Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact hp
    · intro he
      obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp (hE'E he)
      exact ⟨p, ⟨hpS, he⟩, rfl⟩
  have hS'card : t < S'.card := by
    rw [← Finset.card_image_of_injective _ htoEdge_inj, hS'img]
    exact hE'card
  have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀⟩ := hS'ne
  -- Determine the parts `B` where all edges in `E'` coincide.
  let agrees (i : Fin k) : Prop := ∃ u : SupportVertex n k, ∀ e ∈ E', e i = u
  have agrees_dec : DecidablePred agrees := Classical.decPred agrees
  -- Construct `y`: match `enc p₀` on parts in `B`, and set all-`true` on parts outside `B`.
  let y : KOVVar k n d → Bool := fun (i, j, l) =>
    if agrees i then enc p₀ (i, j, l) else true
  -- First, show `y` strictly dominates `enc p` for every `p ∈ S'`.
  have hy_ge : ∀ p ∈ S', enc p ≤ y := by
    intro p hp ⟨i, j, l⟩
    dsimp only [y]
    split_ifs with hB
    · obtain ⟨u, hu⟩ := hB
      have hshare : supportEdge p.1 p.2 i = supportEdge p₀.1 p₀.2 i :=
        (hu _ (Finset.mem_filter.mp hp).2).trans (hu _ (Finset.mem_filter.mp hp₀).2).symm
      exact le_of_eq (supportGraph_tuple_eq_of_share P hshare j l)
    · exact Bool.le_true _
  -- Check that `agrees i` fails for at least one `i : Fin k` (since `S'.card ≥ 2`).
  have hBbar_ne : ∃ i₀ : Fin k, ¬ agrees i₀ := by
    obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp (by omega : 1 < S'.card)
    have hedgene : toEdge p₁ ≠ toEdge p₂ := fun h => hpne (htoEdge_inj h)
    have hdiff : ∃ i₀ : Fin k, toEdge p₁ i₀ ≠ toEdge p₂ i₀ := by
      by_contra hall
      push Not at hall
      exact hedgene (funext hall)
    obtain ⟨i₀, hi₀⟩ := hdiff
    refine ⟨i₀, fun ⟨u, hu⟩ => hi₀ ?_⟩
    exact (hu _ (Finset.mem_filter.mp hp₁).2).trans (hu _ (Finset.mem_filter.mp hp₂).2).symm
  -- Since `y > enc p₀` and `enc p₀` is a maxterm, `kInt k n d y = true`.
  have hy_gt : enc p₀ < y := by
    refine lt_of_le_of_ne (hy_ge p₀ hp₀) ?_
    intro heq
    obtain ⟨i₀, hi₀⟩ := hBbar_ne
    obtain ⟨l₀, hl₀⟩ := P.nonempty (p₀.2 i₀)
    have hfalse : enc p₀ (i₀, p₀.1 i₀, l₀) = false :=
      (mkMaxterm_eq_false_iff p₀.1 (P.permute p₀.2) i₀ (p₀.1 i₀) l₀).mpr ⟨rfl, hl₀⟩
    have htrue : y (i₀, p₀.1 i₀, l₀) = true := by
      simp [y, hi₀]
    have hval := congrFun heq (i₀, p₀.1 i₀, l₀)
    rw [hfalse, htrue] at hval
    cases hval
  have hy_one : kInt k n d y = true :=
    (mkMaxterm_isMaximalZeroInput p₀.1 (P.permute p₀.2)).2 y hy_gt
  -- Show `y` is an upper `t`-limit for `M`.
  refine ⟨y, hy_one, fun T hT => ?_⟩
  let bad (v : KOVVar k n d) : Finset ((Fin k → Fin n) × Equiv.Perm (Fin k)) :=
    S'.filter fun p => enc p v ≠ y v
  have hbad_le_one : ∀ v ∈ T, (bad v).card ≤ 1 := by
    intro ⟨i, j, l⟩ _
    by_cases hB : agrees i
    · have hzero : bad (i, j, l) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hpS', hneq⟩ := Finset.mem_filter.mp hp
        apply hneq
        have hBagree := hB
        obtain ⟨u, hu⟩ := hB
        have hshare : supportEdge p.1 p.2 i = supportEdge p₀.1 p₀.2 i :=
          (hu _ (Finset.mem_filter.mp hpS').2).trans (hu _ (Finset.mem_filter.mp hp₀).2).symm
        have heq := supportGraph_tuple_eq_of_share P hshare j l
        simpa [y, hBagree] using heq
      simp [hzero]
    · have hdiff : ∀ e₁ ∈ E', ∀ e₂ ∈ E', e₁ ≠ e₂ → e₁ i ≠ e₂ i := by
        rcases hE'sun i with hsame | hd
        · exact absurd hsame hB
        · exact hd
      rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      by_contra hpne
      obtain ⟨hp₁S', hne₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hp₂S', hne₂⟩ := Finset.mem_filter.mp hp₂
      have hytrue : y (i, j, l) = true := by simp [y, hB]
      have hf₁ : enc p₁ (i, j, l) = false := Bool.eq_false_of_not_eq_true (hytrue ▸ hne₁)
      have hf₂ : enc p₂ (i, j, l) = false := Bool.eq_false_of_not_eq_true (hytrue ▸ hne₂)
      have hvi : supportEdge p₁.1 p₁.2 i ≠ supportEdge p₂.1 p₂.2 i :=
        hdiff _ (Finset.mem_filter.mp hp₁S').2 _ (Finset.mem_filter.mp hp₂S').2
          (fun heq => hpne (htoEdge_inj heq))
      rcases supportGraph_tuple_coDisjoint_of_ne P hvi (j, l) with ht₁ | ht₂
      · change enc p₁ (i, j, l) = true at ht₁
        rw [hf₁] at ht₁
        cases ht₁
      · change enc p₂ (i, j, l) = true at ht₂
        rw [hf₂] at ht₂
        cases ht₂
  have hunion_card : (T.biUnion bad).card < S'.card := by
    calc (T.biUnion bad).card ≤ ∑ v ∈ T, (bad v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ T, 1 := Finset.sum_le_sum hbad_le_one
      _ = T.card := by simp
      _ ≤ t := hT
      _ < S'.card := hS'card
  have hnonempty : (S' \ T.biUnion bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : S' ⊆ T.biUnion bad := Finset.sdiff_eq_empty_iff_subset.mp hempty
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hunion_card)
  obtain ⟨p, hpdiff⟩ := hnonempty
  obtain ⟨hpS', hpnbad⟩ := Finset.mem_sdiff.mp hpdiff
  have hpM : enc p ∈ M := (Finset.mem_filter.mp (Finset.mem_filter.mp hpS').1).2
  have hne_y : y ≠ enc p := by
    intro heq
    have hkf : kInt k n d y = false :=
      heq ▸ kInt_eq_false_of_mem_permMaxterms P (hMsub hpM)
    rw [hy_one] at hkf
    cases hkf
  refine ⟨enc p, hpM, hne_y, hy_ge p hpS', fun v hvT => ?_⟩
  by_contra hneq
  apply hpnbad
  exact Finset.mem_biUnion.mpr ⟨v, hvT, Finset.mem_filter.mpr ⟨hpS', fun h => hneq h.symm⟩⟩

end UpperTLimits

/-! ### Averaging Helper -/

section Averaging

/-- Pigeonhole averaging: if every element of `N` is falsified by at least one `m ∈ middle`,
and `N` is covered by `middle`, then some `m ∈ middle` falsifies at least `N.card / middle.length`
elements, i.e., `N.card ≤ middle.length * M` where `M` is the max falsified count. -/
private theorem exists_middle_large_zero_set {α β : Type*}
    (middle : List β) (hmid : middle ≠ []) (N : Finset α) (zeroSet : β → Finset α)
    (hcover : ∀ x ∈ N, ∃ m ∈ middle, x ∈ zeroSet m)
    (hsub : ∀ m ∈ middle, zeroSet m ⊆ N) :
    ∃ m ∈ middle, N.card ≤ middle.length * (zeroSet m).card := by
  classical
  have hne : middle.toFinset.Nonempty := by
    rcases List.exists_mem_of_ne_nil middle hmid with ⟨m₀, hm₀⟩
    exact ⟨m₀, List.mem_toFinset.mpr hm₀⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image middle.toFinset
    (fun m => (zeroSet m).card) hne
  have hm_list : m ∈ middle := List.mem_toFinset.mp hm_mem
  have hNsub : N ⊆ middle.toFinset.biUnion zeroSet := by
    intro x hx
    obtain ⟨m', hm', hxm'⟩ := hcover x hx
    exact Finset.mem_biUnion.mpr ⟨m', List.mem_toFinset.mpr hm', hxm'⟩
  have hNle : N.card ≤ middle.toFinset.card * (zeroSet m).card := by
    calc N.card ≤ (middle.toFinset.biUnion zeroSet).card := Finset.card_le_card hNsub
      _ ≤ ∑ m' ∈ middle.toFinset, (zeroSet m').card := Finset.card_biUnion_le
      _ ≤ ∑ _m' ∈ middle.toFinset, (zeroSet m).card :=
        Finset.sum_le_sum fun m' hm' => hm_max m' hm'
      _ = middle.toFinset.card * (zeroSet m).card := by simp
  have _ := hsub m hm_list
  refine ⟨m, hm_list, hNle.trans (Nat.mul_le_mul_right _ (List.toFinset_card_le middle))⟩

end Averaging

/-! ### Theorems 25, 17, 1, 2 and Corollary 18 -/

section LowerBounds

/-- When `t = 0` and `1 ≤ k`, `1 ≤ n`, `1 ≤ d`, no
$\mathrm{AND} \circ \mathrm{OR} \circ \mathcal{C}_0^+$ circuit can compute `kInt k n d`, because
$\mathcal{C}_0^+$ functions (and hence their ORs) are anti-monotone while
`kInt k n d (fun _ => false) = false < true = kInt k n d (fun _ => true)`. -/
private theorem not_eval_eq_kInt_of_bottomPosUnate_zero {k n d : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (C : AndOrGenCircuit (KOVVar k n d)) (hC : C.HasBottomPosUnate 0)
    (heval : ∀ x, C.eval x = kInt k n d x) : False := by
  let x0 : KOVVar k n d → Bool := fun _ => false
  let x1 : KOVVar k n d → Bool := fun _ => true
  have hx0_k : kInt k n d x0 = false := by
    rw [kInt_eq_false_iff]
    refine ⟨fun _ => ⟨0, hn⟩, fun _ => ⟨⟨0, hk⟩, rfl⟩⟩
  have hx1_k : kInt k n d x1 = true := by
    rw [kInt_eq_true_iff]
    intro _
    exact ⟨⟨0, hd⟩, fun _ => rfl⟩
  have hx0_c : C.eval x0 = false := (heval x0).trans hx0_k
  obtain ⟨m, hm, hmfalse⟩ := (AndOrGenCircuit.eval_eq_false_iff C x0).mp hx0_c
  have hy_lim : IsUpperTLimit 0 ({x0} : Set (KOVVar k n d → Bool)) x1 := by
    intro T hT
    have hTempty : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
    subst hTempty
    refine ⟨x0, Set.mem_singleton x0, ?_, fun _ => Bool.false_le _,
      fun _ hv => False.elim (by simp at hv)⟩
    intro heq
    have := congrFun heq (⟨0, hk⟩, ⟨0, hn⟩, ⟨0, hd⟩)
    simp [x0, x1] at this
  have hx1_m : C.evalMiddle m x1 = false :=
    C.evalMiddle_eq_false_of_isUpperTLimit hC (fun x hx => by
      rw [Set.mem_singleton_iff.mp hx]
      exact hmfalse) hy_lim
  have hx1_c : C.eval x1 = false :=
    (AndOrGenCircuit.eval_eq_false_iff C x1).mpr ⟨m, hm, hx1_m⟩
  rw [heval x1, hx1_k] at hx1_c
  cases hx1_c

/-- **Theorem 25 ($\mathrm{AND} \circ \mathrm{OR} \circ \mathcal{C}_t^+$ lower bound for
$k\text{-}\mathrm{Int}_{n,d}$).** For all $2 \le k \le d$, $n, t \in \mathbb{N}$, any
$\mathrm{AND} \circ \mathrm{OR} \circ \mathcal{C}_t^+$ circuit computing
$k\text{-}\mathrm{Int}_{n,d}$ has top fan-in $s$ satisfying $2 n^k \le s t^k$. -/
theorem andOrGen_kInt_lowerBound {k n d t : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    (C : AndOrGenCircuit (KOVVar k n d)) (hC : C.HasBottomPosUnate t)
    (heval : ∀ x, C.eval x = kInt k n d x) :
    2 * n ^ k ≤ C.topFanIn * t ^ k := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show k ≠ 0 by omega]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exfalso
    exact not_eval_eq_kInt_of_bottomPosUnate_zero (by omega) hn (by omega) C hC heval
  by_contra hlt
  push Not at hlt
  let P := OrderedPartition.canonical k d (by omega) hkd
  let N : Finset (KOVVar k n d → Bool) := permMaxterms P n
  have hNcard : N.card = k.factorial * n ^ k := card_permMaxterms P n
  have hmid : C.middle ≠ [] := by
    intro hempty
    let x0 : KOVVar k n d → Bool := fun _ => false
    have hc1 : C.eval x0 = true := C.eval_of_middle_nil hempty x0
    have hk0 : kInt k n d x0 = false := by
      rw [kInt_eq_false_iff]
      exact ⟨fun _ => ⟨0, hn⟩, fun _ => ⟨⟨0, by omega⟩, rfl⟩⟩
    rw [heval x0, hk0] at hc1
    cases hc1
  let zeroSet (m : List (Fin C.bottom.length)) : Finset (KOVVar k n d → Bool) :=
    N.filter fun x => C.evalMiddle m x = false
  have hcover : ∀ x ∈ N, ∃ m ∈ C.middle, x ∈ zeroSet m := by
    intro x hx
    have hkx : kInt k n d x = false := kInt_eq_false_of_mem_permMaxterms P hx
    have hcx : C.eval x = false := (heval x).trans hkx
    obtain ⟨m, hm, hmfalse⟩ := (AndOrGenCircuit.eval_eq_false_iff C x).mp hcx
    exact ⟨m, hm, Finset.mem_filter.mpr ⟨hx, hmfalse⟩⟩
  have hsub : ∀ m ∈ C.middle, zeroSet m ⊆ N := fun _ _ => Finset.filter_subset _ _
  obtain ⟨m, hm, havg⟩ := exists_middle_large_zero_set C.middle hmid N zeroSet hcover hsub
  have heven : 2 ∣ k.factorial := Nat.dvd_factorial (by omega) hk
  obtain ⟨r, hr⟩ := heven
  have hrpos : 1 ≤ r := by
    have hkf : 0 < k.factorial := Nat.factorial_pos k
    omega
  have hhalf : k.factorial * t ^ k / 2 = r * t ^ k := by
    rw [hr, mul_assoc, Nat.mul_div_right _ (by omega)]
  have hNgt : C.topFanIn * (k.factorial * t ^ k / 2) < N.card := by
    rw [hNcard, hhalf, hr]
    calc C.topFanIn * (r * t ^ k) = r * (C.topFanIn * t ^ k) := by ring
      _ < r * (2 * n ^ k) := Nat.mul_lt_mul_of_pos_left hlt hrpos
      _ = 2 * r * n ^ k := by ring
  have hMgt : k.factorial * t ^ k / 2 < (zeroSet m).card := by
    have havg' : C.topFanIn * (k.factorial * t ^ k / 2) < C.topFanIn * (zeroSet m).card :=
      lt_of_lt_of_le hNgt havg
    exact Nat.lt_of_mul_lt_mul_left havg'
  have hzm_sub : zeroSet m ⊆ permMaxterms P n := Finset.filter_subset _ _
  obtain ⟨y, hy_one, hy_lim⟩ := exists_upperTLimit_of_permMaxterms hk ht P (zeroSet m) hzm_sub hMgt
  have hm_y : C.evalMiddle m y = false :=
    C.evalMiddle_eq_false_of_isUpperTLimit hC
      (fun x hx => (Finset.mem_filter.mp hx).2) hy_lim
  have hc_y : C.eval y = false := (AndOrGenCircuit.eval_eq_false_iff C y).mpr ⟨m, hm, hm_y⟩
  rw [heval y, hy_one] at hc_y
  cases hc_y

/-- Real-valued form of Theorem 25 for `1 ≤ t`: $2 (n / t)^k \le s$. -/
theorem andOrGen_kInt_lowerBound_real {k n d t : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) (ht : 1 ≤ t)
    (C : AndOrGenCircuit (KOVVar k n d)) (hC : C.HasBottomPosUnate t)
    (heval : ∀ x, C.eval x = kInt k n d x) :
    2 * ((n : ℝ) / (t : ℝ)) ^ k ≤ (C.topFanIn : ℝ) := by
  have hnat := andOrGen_kInt_lowerBound hk hkd C hC heval
  have hreal : (2 : ℝ) * (n : ℝ) ^ k ≤ (C.topFanIn : ℝ) * (t : ℝ) ^ k := by
    exact_mod_cast hnat
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hpow : (0 : ℝ) < (t : ℝ) ^ k := pow_pos htpos k
  rw [div_pow, mul_div_assoc', div_le_iff₀ hpow]
  exact hreal

/-- **Theorem 25 (for $\mathrm{AND} \circ \mathrm{OR} \circ \mathrm{AND}$ circuits).** Every
$\mathrm{AND} \circ \mathrm{OR} \circ \mathrm{AND}$ circuit with bottom positive fan-in at most `t`
computing `kInt k n d` ($2 \le k \le d$) has top fan-in satisfying $2 n^k \le s t^k$. -/
theorem andOrAnd_kInt_lowerBound {k n d t : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    (C : AndOrAndCircuit (KOVVar k n d)) (hC : C.HasBottomPosFanIn t)
    (heval : ∀ x, C.eval x = kInt k n d x) :
    2 * n ^ k ≤ C.topFanIn * t ^ k := by
  rw [← C.toGen_topFanIn]
  exact andOrGen_kInt_lowerBound hk hkd C.toGen (AndOrAndCircuit.toGen_hasBottomPosUnate hC)
    (fun x => (C.toGen_eval x).trans (heval x))

/-- **Theorem 25 (with total bottom fan-in `≤ t`).** -/
theorem andOrAnd_kInt_lowerBound_of_hasBottomFanIn {k n d t : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    (C : AndOrAndCircuit (KOVVar k n d)) (hC : C.HasBottomFanIn t)
    (heval : ∀ x, C.eval x = kInt k n d x) :
    2 * n ^ k ≤ C.topFanIn * t ^ k :=
  andOrAnd_kInt_lowerBound hk hkd C hC.hasBottomPosFanIn heval

/-- **Theorem 17 (Warm-up: $2\text{-}\mathrm{Int}_{n,d}$).** For $d \ge 2$, any
$\mathrm{AND} \circ \mathrm{OR} \circ \mathcal{C}_t^+$ circuit computing
$2\text{-}\mathrm{Int}_{n,d}$
satisfies $2 n^2 \le s t^2$ (hence $s \ge 2 (n / t)^2$ when $t \ge 1$). -/
theorem andOrGen_twoInt_lowerBound {n d t : ℕ} (hd : 2 ≤ d)
    (C : AndOrGenCircuit (TwoOVVar n d)) (hC : C.HasBottomPosUnate t)
    (heval : ∀ x, C.eval x = twoInt n d x) :
    2 * n ^ 2 ≤ C.topFanIn * t ^ 2 := by
  let e := twoOVVarEquiv n d
  let C' : AndOrGenCircuit (KOVVar 2 n d) :=
    { bottom := C.bottom.map fun g z => g (z ∘ e.symm)
      middle := C.middle.map fun m => m.map fun i => ⟨i.val, by simp⟩ }
  have hC' : C'.HasBottomPosUnate t := by
    intro g hg
    simp only [C', List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    obtain ⟨fmono, s, hmono, hs, hfg⟩ := hC g₀ hg₀
    refine ⟨fun z => fmono (z ∘ e.symm), s ∘ e, ?_, ?_, fun x => ?_⟩
    · intro z₁ z₂ hz
      exact hmono _ _ fun q => hz (e.symm q)
    · have hcard : (Finset.univ.filter fun v : KOVVar 2 n d => (s ∘ e) v = false).card =
          (Finset.univ.filter fun w : TwoOVVar n d => s w = false).card := by
        refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
        · intro v hv
          simpa using hv
        · intro v₁ _ v₂ _ h
          exact e.injective h
        · intro w hw
          refine ⟨e.symm w, ?_, e.right_inv w⟩
          simpa using hw
      rw [hcard]
      exact hs
    · dsimp only
      rw [hfg (x ∘ e.symm)]
      congr 1
      funext w
      simp
  have heval' : ∀ x : KOVVar 2 n d → Bool, C'.eval x = kInt 2 n d x := by
    intro x
    have hc : C'.eval x = C.eval (x ∘ e.symm) := by
      rw [Bool.eq_iff_iff, AndOrGenCircuit.eval_eq_true_iff, AndOrGenCircuit.eval_eq_true_iff]
      simp only [C', List.mem_map, AndOrGenCircuit.evalMiddle_eq_true_iff,
        List.get_eq_getElem, List.getElem_map, forall_exists_index, and_imp]
      constructor
      · rintro h m hm
        obtain ⟨i, hi, hit⟩ := h _ m hm rfl
        obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hi
        exact ⟨i₀, hi₀, hit⟩
      · rintro h m' m hm rfl
        obtain ⟨i, hi, hit⟩ := h m hm
        refine ⟨⟨i.val, by simp⟩, List.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
        simpa [Function.comp_def] using hit
    rw [hc, heval (x ∘ e.symm), ← kInt_two_eq_twoInt n d (x ∘ e.symm)]
    congr 1
    funext v
    simp [e]
  have hbound := andOrGen_kInt_lowerBound (k := 2) le_rfl hd C' hC' heval'
  rw [AndOrGenCircuit.topFanIn_eq] at hbound
  simpa [C', AndOrGenCircuit.topFanIn_eq] using hbound

/-- **Corollary 18.** For $d \ge 2$ and $t \ge 1$, any
$\mathrm{OR} \circ \mathrm{AND} \circ \mathrm{OR}$ circuit with bottom fan-in (or bottom negation
fan-in) at most `t` computing $2\text{-}\mathrm{OV}_{n,d}$ has top fan-in $s \ge 2 (n / t)^2$
(and $2 n^2 \le s t^2$). -/
theorem orAndOr_twoOV_lowerBound {n d t : ℕ} (hd : 2 ≤ d)
    (C : OrAndOrCircuit (TwoOVVar n d)) (hC : C.HasBottomNegFanIn t)
    (heval : ∀ x, C.eval x = twoOV n d x) :
    2 * n ^ 2 ≤ C.topFanIn * t ^ 2 := by
  have heval_neg : ∀ x, C.negate.eval x = twoInt n d x := by
    intro x
    rw [C.eval_negate, heval x, twoOV_eq_not_twoInt, Bool.not_not]
  rw [← C.negate_topFanIn, ← C.negate.toGen_topFanIn]
  exact andOrGen_twoInt_lowerBound hd C.negate.toGen
    (AndOrAndCircuit.toGen_hasBottomPosUnate (C.hasBottomPosFanIn_negate hC))
    (fun x => (C.negate.toGen_eval x).trans (heval_neg x))

/-- **Theorem 1 ($\mathrm{OR} \circ \mathrm{AND} \circ \mathrm{OR}$ lower bound for
$k\text{-}\mathrm{OV}_{n,d}$).** For all $2 \le k \le d$, any
$\mathrm{OR} \circ \mathrm{AND} \circ \mathrm{OR}$ circuit with bottom fan-in (or bottom negation
fan-in) at most `t` computing $k\text{-}\mathrm{OV}_{n,d}$ has top fan-in $s$ satisfying
$2 n^k \le s t^k$. -/
theorem orAndOr_kOV_lowerBound {k n d t : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    (C : OrAndOrCircuit (KOVVar k n d)) (hC : C.HasBottomNegFanIn t)
    (heval : ∀ x, C.eval x = kOV k n d x) :
    2 * n ^ k ≤ C.topFanIn * t ^ k := by
  rw [← C.negate_topFanIn]
  refine andOrAnd_kInt_lowerBound hk hkd C.negate (C.hasBottomPosFanIn_negate hC) fun x => ?_
  rw [C.eval_negate, heval x, kOV_eq_not_kInt, Bool.not_not]

/-- **Theorem 1 (real-valued ratio form for `1 ≤ t`, including total gate count `C.size`).** -/
theorem orAndOr_kOV_lowerBound_real {k n d t : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) (ht : 1 ≤ t)
    (C : OrAndOrCircuit (KOVVar k n d)) (hC : C.HasBottomFanIn t)
    (heval : ∀ x, C.eval x = kOV k n d x) :
    2 * ((n : ℝ) / (t : ℝ)) ^ k ≤ (C.topFanIn : ℝ) ∧
    2 * ((n : ℝ) / (t : ℝ)) ^ k ≤ (C.size : ℝ) := by
  have hnat := orAndOr_kOV_lowerBound hk hkd C hC.hasBottomNegFanIn heval
  have hreal : (2 : ℝ) * (n : ℝ) ^ k ≤ (C.topFanIn : ℝ) * (t : ℝ) ^ k := by
    exact_mod_cast hnat
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hpow : (0 : ℝ) < (t : ℝ) ^ k := pow_pos htpos k
  have htop : 2 * ((n : ℝ) / (t : ℝ)) ^ k ≤ (C.topFanIn : ℝ) := by
    rw [div_pow, mul_div_assoc', div_le_iff₀ hpow]
    exact hreal
  have hsz : (C.topFanIn : ℝ) ≤ (C.size : ℝ) := by
    exact_mod_cast C.topFanIn_le_size
  exact ⟨htop, htop.trans hsz⟩

/-- **Theorem 1 (disjunction of $t$-CNFs form via `OrAndOrCircuit.ofCNFList`).** -/
theorem cnfList_kOV_lowerBound {k n d t : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    (Fs : List (CNF (KOVVar k n d))) (hFs : ∀ φ ∈ Fs, ∀ c ∈ φ, c.length ≤ t)
    (heval : ∀ x, (Fs.any fun φ => φ.eval x) = kOV k n d x) :
    2 * n ^ k ≤ Fs.length * t ^ k := by
  have h1 := orAndOr_kOV_lowerBound hk hkd (OrAndOrCircuit.ofCNFList Fs)
    (OrAndOrCircuit.ofCNFList_hasBottomFanIn hFs).hasBottomNegFanIn
    (fun x => (OrAndOrCircuit.ofCNFList_eval Fs x).trans (heval x))
  simpa using h1

/-- **Theorem 2 ($\mathrm{OR} \circ \mathrm{AND} \circ \mathcal{C}_t^-$ lower bound for
$k\text{-}\mathrm{OV}_{n,d}$).** For all $2 \le k \le d$, any
$\mathrm{OR} \circ \mathrm{AND} \circ \mathcal{C}_t^-$ circuit computing
$k\text{-}\mathrm{OV}_{n,d}$ has top fan-in $s$ satisfying $2 n^k \le s t^k$ (and
$2 (n / t)^k \le s$ for $t \ge 1$). -/
theorem orAndGen_kOV_lowerBound {k n d t : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    (C : OrAndGenCircuit (KOVVar k n d)) (hC : C.HasBottomNegUnate t)
    (heval : ∀ x, C.eval x = kOV k n d x) :
    2 * n ^ k ≤ C.topFanIn * t ^ k := by
  rw [← C.negate_topFanIn]
  refine andOrGen_kInt_lowerBound hk hkd C.negate (C.hasBottomPosUnate_negate hC) fun x => ?_
  rw [C.eval_negate, heval x, kOV_eq_not_kInt, Bool.not_not]

/-- Real-valued form of Theorem 2 for `1 ≤ t`. -/
theorem orAndGen_kOV_lowerBound_real {k n d t : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) (ht : 1 ≤ t)
    (C : OrAndGenCircuit (KOVVar k n d)) (hC : C.HasBottomNegUnate t)
    (heval : ∀ x, C.eval x = kOV k n d x) :
    2 * ((n : ℝ) / (t : ℝ)) ^ k ≤ (C.topFanIn : ℝ) := by
  have hnat := orAndGen_kOV_lowerBound hk hkd C hC heval
  have hreal : (2 : ℝ) * (n : ℝ) ^ k ≤ (C.topFanIn : ℝ) * (t : ℝ) ^ k := by
    exact_mod_cast hnat
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hpow : (0 : ℝ) < (t : ℝ) ^ k := pow_pos htpos k
  rw [div_pow, mul_div_assoc', div_le_iff₀ hpow]
  exact hreal

/-! ### Edge Case $k = 1$: Sharp Bound $n \le s t$ and Counterexample to Factor $2$ -/

/-- When $k = 1$ and $d \ge 1$, the sharp top fan-in lower bound for $1\text{-}\mathrm{Int}_{n,d}$
is $n \le s t$ (rather than $2 n \le s t$). -/
theorem andOrGen_oneInt_lowerBound {n d t : ℕ} (hd : 1 ≤ d)
    (C : AndOrGenCircuit (KOVVar 1 n d)) (hC : C.HasBottomPosUnate t)
    (heval : ∀ x, C.eval x = kInt 1 n d x) :
    n ≤ C.topFanIn * t := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exfalso
    exact not_eval_eq_kInt_of_bottomPosUnate_zero le_rfl hn hd C hC heval
  by_contra hlt
  push Not at hlt
  let P := OrderedPartition.canonical 1 d le_rfl hd
  let N : Finset (KOVVar 1 n d → Bool) := permMaxterms P n
  have hNcard : N.card = n := by
    simpa [N] using card_permMaxterms P n
  have hmid : C.middle ≠ [] := by
    intro hempty
    let x0 : KOVVar 1 n d → Bool := fun _ => false
    have hc1 : C.eval x0 = true := C.eval_of_middle_nil hempty x0
    have hk0 : kInt 1 n d x0 = false := by
      rw [kInt_eq_false_iff]
      exact ⟨fun _ => ⟨0, hn⟩, fun _ => ⟨0, rfl⟩⟩
    rw [heval x0, hk0] at hc1
    cases hc1
  let zeroSet (m : List (Fin C.bottom.length)) : Finset (KOVVar 1 n d → Bool) :=
    N.filter fun x => C.evalMiddle m x = false
  have hcover : ∀ x ∈ N, ∃ m ∈ C.middle, x ∈ zeroSet m := by
    intro x hx
    have hkx : kInt 1 n d x = false := kInt_eq_false_of_mem_permMaxterms P hx
    have hcx : C.eval x = false := (heval x).trans hkx
    obtain ⟨m, hm, hmfalse⟩ := (AndOrGenCircuit.eval_eq_false_iff C x).mp hcx
    exact ⟨m, hm, Finset.mem_filter.mpr ⟨hx, hmfalse⟩⟩
  obtain ⟨m, hm, havg⟩ := exists_middle_large_zero_set C.middle hmid N zeroSet hcover
    (fun _ _ => Finset.filter_subset _ _)
  have hMgt : t < (zeroSet m).card := by
    have hlt' : C.topFanIn * t < N.card := by omega
    have h1 : C.topFanIn * t < C.topFanIn * (zeroSet m).card := lt_of_lt_of_le hlt' havg
    exact Nat.lt_of_mul_lt_mul_left h1
  let y : KOVVar 1 n d → Bool := fun _ => true
  have hy_one : kInt 1 n d y = true := by
    rw [kInt_eq_true_iff]
    intro _
    exact ⟨⟨0, hd⟩, fun _ => rfl⟩
  have hzm_sub : zeroSet m ⊆ permMaxterms P n := Finset.filter_subset _ _
  have hcodisj : ∀ x₁ ∈ zeroSet m, ∀ x₂ ∈ zeroSet m, x₁ ≠ x₂ → IsCoDisjoint x₁ x₂ := by
    intro x₁ hx₁ x₂ hx₂ hne v
    have hx₁' : x₁ ∈ permMaxterms P n := hzm_sub hx₁
    have hx₂' : x₂ ∈ permMaxterms P n := hzm_sub hx₂
    simp only [permMaxterms, Finset.mem_image, Finset.mem_univ, true_and] at hx₁' hx₂'
    obtain ⟨⟨idx₁, σ₁⟩, rfl⟩ := hx₁'
    obtain ⟨⟨idx₂, σ₂⟩, rfl⟩ := hx₂'
    have hσ : σ₁ = σ₂ := Subsingleton.elim _ _
    subst hσ
    have hidx_ne : idx₁ 0 ≠ idx₂ 0 := by
      intro heq
      apply hne
      have hidx_eq : idx₁ = idx₂ := by
        funext r
        fin_cases r
        exact heq
      subst hidx_eq
      rfl
    rcases v with ⟨i, j, l⟩
    fin_cases i
    by_cases hj : j = idx₁ 0
    · right
      rw [mkMaxterm_eq_true_iff]
      left
      exact fun hj2 => hidx_ne (hj.symm.trans hj2)
    · left
      rw [mkMaxterm_eq_true_iff]
      left
      exact hj
  have hy_lim : IsUpperTLimit t (zeroSet m : Set _) y := by
    intro T hT
    let bad (v : KOVVar 1 n d) : Finset (KOVVar 1 n d → Bool) :=
      (zeroSet m).filter fun x => x v ≠ y v
    have hbad_le : ∀ v ∈ T, (bad v).card ≤ 1 := by
      intro v _
      rw [Finset.card_le_one]
      intro x₁ hx₁ x₂ hx₂
      by_contra hne
      have hf₁ : x₁ v = false := by
        simpa [y] using (Finset.mem_filter.mp hx₁).2
      have hf₂ : x₂ v = false := by
        simpa [y] using (Finset.mem_filter.mp hx₂).2
      rcases hcodisj x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1 hne v with
        ht1 | ht2
      · rw [hf₁] at ht1; cases ht1
      · rw [hf₂] at ht2; cases ht2
    have hunion : (T.biUnion bad).card < (zeroSet m).card := by
      calc (T.biUnion bad).card ≤ ∑ v ∈ T, (bad v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ T, 1 := Finset.sum_le_sum hbad_le
        _ = T.card := by simp
        _ ≤ t := hT
        _ < (zeroSet m).card := hMgt
    have hdiff : ((zeroSet m) \ T.biUnion bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      exact absurd (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hempty))
        (not_le_of_gt hunion)
    obtain ⟨x, hx⟩ := hdiff
    obtain ⟨hx_zm, hx_nbad⟩ := Finset.mem_sdiff.mp hx
    refine ⟨x, hx_zm, ?_, fun _ => Bool.le_true _, fun v hvT => ?_⟩
    · intro heq
      have hkf : kInt 1 n d y = false :=
        heq ▸ kInt_eq_false_of_mem_permMaxterms P (hzm_sub hx_zm)
      rw [hy_one] at hkf
      cases hkf
    · by_contra hneq
      apply hx_nbad
      exact Finset.mem_biUnion.mpr ⟨v, hvT, Finset.mem_filter.mpr ⟨hx_zm, fun h => hneq h.symm⟩⟩
  have hm_y : C.evalMiddle m y = false :=
    C.evalMiddle_eq_false_of_isUpperTLimit hC
      (fun x hx => (Finset.mem_filter.mp hx).2) hy_lim
  have hc_y : C.eval y = false := (AndOrGenCircuit.eval_eq_false_iff C y).mpr ⟨m, hm, hm_y⟩
  rw [heval y, hy_one] at hc_y
  cases hc_y

/-- Boundary witness for Theorem 25 when $k = 1$: for $k = 1, d = 1, n = 1, t = 1$, a single
1-literal bottom gate computes $1\text{-}\mathrm{Int}_{1,1}$ with top fan-in $s = 1 < 2 (1/1)^1$.
(Section 3.1–3.2 assumes $k \ge 2$.) -/
theorem theorem25_counterexample_k_one :
    ∃ C : AndOrAndCircuit (KOVVar 1 1 1),
      C.HasBottomFanIn 1 ∧
      (∀ x, C.eval x = kInt 1 1 1 x) ∧
      C.topFanIn * 1 ^ 1 < 2 * 1 ^ 1 := by
  let C : AndOrAndCircuit (KOVVar 1 1 1) :=
    { bottom := [[((0, 0, 0), true)]]
      middle := [[0]] }
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_singleton] at hg
    subst hg
    simp
  · intro x
    have hce : C.eval x = x (0, 0, 0) := by
      rw [Bool.eq_iff_iff, AndOrAndCircuit.eval_eq_true_iff]
      simp [C, AndOrAndCircuit.evalMiddle_eq_true_iff, Term.eval, Literal.eval]
    have hke : kInt 1 1 1 x = x (0, 0, 0) := by
      rw [Bool.eq_iff_iff, kInt_eq_true_iff]
      constructor
      · intro h
        obtain ⟨l, hl⟩ := h (fun _ => 0)
        fin_cases l
        exact hl 0
      · intro hx a
        refine ⟨0, fun i => ?_⟩
        fin_cases i
        change x (0, a 0, 0) = true
        rw [Subsingleton.elim (a 0) 0]
        exact hx
    exact hce.trans hke.symm
  · rw [AndOrAndCircuit.topFanIn_eq]
    simp [C]

end LowerBounds

end Papers.lipics_stacs_2024_25
