module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Bovier, Lisa Hartung, Frank den
   Hollander, "Self-repellent branching random walk", arXiv:2407.15533,
   https://arxiv.org/abs/2407.15533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Self-Repellent Branching Random Walk: Tree Generations and Variational Cost Functionals

Foundational definitions and structural lemmas for the deterministic binary branching tree and the
spread-out, collision, repulsion, and total variational cost functionals of a self-repellent
branching random walk up to time horizon $N$ (`arXiv:2407.15533`, `explosion-arxiv.tex`).

## Main declarations

* `Papers.arxiv_2407_15533.binGen`, `Papers.arxiv_2407_15533.binSubtree`:
  generation-$n$ vertices $\mathbb{T}^{(n)}$ (`List Bool` of length $n$) and the truncated binary
  tree up to generation $N$, together with cardinality, splitting, prefix, and sum identities.
* `Papers.arxiv_2407_15533.binVal`: binary integer valuation of a word in `List Bool`,
  with append/cons formulas, digit-sum representation `binVal_sum_eq`, injectivity on `binGen n`,
  and equivalence with lexicographic order (`binVal_lt_iff_lex`).
* `Papers.arxiv_2407_15533.genSpreadCost`,
  `Papers.arxiv_2407_15533.spreadCost`: per-generation spread-out cost $W_n(h)$ and
  cumulative spread-out cost $S_{\mathrm{spr}}(h, \mathbb{T}^{(N)})$, with parent-increment
  representation `spreadCost_eq_half_sum_incr` and path Cauchy–Schwarz bound
  `abs_sub_root_le_sqrt_two_mul_spreadCost`.
* `Papers.arxiv_2407_15533.collisionCountAt`,
  `Papers.arxiv_2407_15533.totalCollisionTime`,
  `Papers.arxiv_2407_15533.repulsionCost`,
  `Papers.arxiv_2407_15533.totalCost`: generation-$n$ collision count
  $I_{n,\varepsilon}$, cumulative collision local time $J_{N,\varepsilon}$, repulsion penalty
  $S_{\mathrm{rep}}$, and total variational energy $S(h, \mathbb{T}^{(N)})$.
* `Papers.arxiv_2407_15533.spreadLength`: generation-$N$ spatial diameter $L_N$ of a
  particle configuration.
* `Papers.arxiv_2407_15533.IsCostMinimizer`,
  `Papers.arxiv_2407_15533.exists_isCostMinimizer_root_zero`: global cost minimizers
  and existence of a rooted global minimizer ($h([]) = 0$) for $\beta \ge 0$ via lower
  semicontinuity and compactness on the finite binary subtree.

## Source correspondence

Corresponds to Section 1.3 (`\label{ss.notation}`, lines 370–440 of `explosion-arxiv.tex`):
* Binary tree $\mathbb{T}$, generation $\mathbb{T}^{(n)}$, ancestors, and lexicographic order:
  `binGen`, `binSubtree`, `take_mem_binGen`, `binVal`, `binVal_lt_iff_lex`.
* `\label{spread.0}` and `\label{spread}`: `genSpreadCost`, `spreadCost`,
  `spreadCost_eq_half_sum_incr`.
* `\label{penalty}`, and `\label{penal.101}`: `collisionCountAt`,
  `totalCollisionTime`, `repulsionCost`.
* `\label{all.1}`: `totalCost`, `IsCostMinimizer`, `exists_isCostMinimizer_root_zero`.
* `\label{main.4}`: `spreadLength`, `abs_sub_le_spreadLength`, `exists_sub_eq_spreadLength`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_15533

/-! ### Binary tree generations and subtrees -/

/-- Embedding that appends a Boolean bit `b` to the end of a binary word. -/
def appendBoolEmb (b : Bool) : List Bool ↪ List Bool :=
  ⟨fun z ↦ z ++ [b], fun _ _ h ↦ List.append_inj_left' h rfl⟩

/-- Evaluating `appendBoolEmb b` appends `[b]`. -/
@[simp, grind =]
theorem appendBoolEmb_apply (b : Bool) (z : List Bool) : appendBoolEmb b z = z ++ [b] := by rfl

/-- Embedding that prepends a Boolean bit `b` to the front of a binary word. -/
def consBoolEmb (b : Bool) : List Bool ↪ List Bool :=
  ⟨fun z ↦ b :: z, fun _ _ h ↦ (List.cons.inj h).2⟩

/-- Evaluating `consBoolEmb b` prepends `b`. -/
@[simp, grind =]
theorem consBoolEmb_apply (b : Bool) (z : List Bool) : consBoolEmb b z = b :: z := by rfl

/-- Right-extensions of `s` by `false` and `true` are disjoint. -/
theorem disjoint_map_appendBoolEmb (s : Finset (List Bool)) :
    Disjoint (s.map (appendBoolEmb false)) (s.map (appendBoolEmb true)) := by
  rw [Finset.disjoint_left]
  intro w hw₀ hw₁
  rcases Finset.mem_map.mp hw₀ with ⟨z₀, _, rfl⟩
  rcases Finset.mem_map.mp hw₁ with ⟨z₁, _, h⟩
  have hlast := congrArg List.getLast? h
  simp at hlast

/-- Left-extensions of `s` by `false` and `true` are disjoint. -/
theorem disjoint_map_consBoolEmb (s : Finset (List Bool)) :
    Disjoint (s.map (consBoolEmb false)) (s.map (consBoolEmb true)) := by
  rw [Finset.disjoint_left]
  intro w hw₀ hw₁
  rcases Finset.mem_map.mp hw₀ with ⟨z₀, _, rfl⟩
  rcases Finset.mem_map.mp hw₁ with ⟨z₁, _, h⟩
  simp at h

/-- Generation-$n$ vertices $\mathbb{T}^{(n)}$ of the binary tree, represented as binary words
`List Bool` of length $n$. -/
def binGen : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 =>
    ((binGen n).map (appendBoolEmb false)).disjUnion
      ((binGen n).map (appendBoolEmb true))
      (disjoint_map_appendBoolEmb (binGen n))

/-- Generation $0$ consists solely of the root `[]`. -/
@[simp, grind =]
theorem binGen_zero : binGen 0 = {[]} := by rfl

/-- Generation $n + 1$ is the disjoint union of right-extensions of generation $n$ by `false` and
`true`. -/
theorem binGen_succ (n : ℕ) :
    binGen (n + 1) =
      ((binGen n).map (appendBoolEmb false)).disjUnion
        ((binGen n).map (appendBoolEmb true))
        (disjoint_map_appendBoolEmb (binGen n)) := by rfl

/-- A binary word belongs to `binGen n` if and only if its length is `n`. -/
@[simp, grind =]
theorem mem_binGen_iff {z : List Bool} {n : ℕ} : z ∈ binGen n ↔ z.length = n := by
  induction n generalizing z with
  | zero => simp [List.length_eq_zero_iff]
  | succ n ih =>
    rw [binGen_succ, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) <;> simp [ih.mp hw]
    · intro hz
      have hne : z ≠ [] := by rintro rfl; simp at hz
      have hsplit : z.dropLast ++ [z.getLast hne] = z := List.dropLast_append_getLast hne
      have hlen : z.dropLast.length = n := by rw [List.length_dropLast, hz, Nat.add_sub_cancel]
      cases hlast : z.getLast hne
      · exact Or.inl ⟨z.dropLast, ih.mpr hlen, by simpa [hlast] using hsplit⟩
      · exact Or.inr ⟨z.dropLast, ih.mpr hlen, by simpa [hlast] using hsplit⟩

/-- Generation `n` contains $2^n$ binary words. -/
@[simp, grind =]
theorem card_binGen (n : ℕ) : (binGen n).card = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [binGen_succ, Finset.card_disjUnion, Finset.card_map, Finset.card_map, ih, Nat.pow_succ]
    omega

/-- Every generation `binGen n` is nonempty. -/
theorem binGen_nonempty (n : ℕ) : (binGen n).Nonempty := by
  rw [← Finset.card_pos, card_binGen]
  positivity

/-- Generation $n + 1$ is also the disjoint union of left-extensions of generation $n$ by
`false :: ·` and `true :: ·`. -/
theorem binGen_succ_cons (n : ℕ) :
    binGen (n + 1) =
      ((binGen n).map (consBoolEmb false)).disjUnion
        ((binGen n).map (consBoolEmb true))
        (disjoint_map_consBoolEmb (binGen n)) := by
  ext w
  rw [mem_binGen_iff, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map]
  cases w with
  | nil => simp
  | cons b z => cases b <;> simp

/-- Summing a function over `binGen (n + 1)` splits over the two children `z ++ [false]` and
`z ++ [true]` of `z ∈ binGen n`. -/
theorem sum_binGen_succ_append {M : Type*} [AddCommMonoid M] (f : List Bool → M) (n : ℕ) :
    ∑ w ∈ binGen (n + 1), f w = ∑ z ∈ binGen n, (f (z ++ [false]) + f (z ++ [true])) := by
  rw [binGen_succ, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
  rfl

/-- Summing a function over `binGen (n + 1)` splits into the `false :: z` and `true :: z`
subtrees over `z ∈ binGen n`. -/
theorem sum_binGen_succ_cons {M : Type*} [AddCommMonoid M] (f : List Bool → M) (n : ℕ) :
    ∑ w ∈ binGen (n + 1), f w =
      (∑ z ∈ binGen n, f (false :: z)) + ∑ z ∈ binGen n, f (true :: z) := by
  rw [binGen_succ_cons, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  rfl

/-- Summing over generation `m + k` factors as a double sum over ancestors `z ∈ binGen m` and
length-`k` continuations `y ∈ binGen k`. -/
theorem sum_binGen_append_split {M : Type*} [AddCommMonoid M] (f : List Bool → M) (m k : ℕ) :
    ∑ w ∈ binGen (m + k), f w = ∑ z ∈ binGen m, ∑ y ∈ binGen k, f (z ++ y) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, sum_binGen_succ_append, ih (fun z ↦ f (z ++ [false]) + f (z ++ [true]))]
    simp_rw [sum_binGen_succ_append, List.append_assoc]

/-- Taking the length-`k` prefix of a generation-`n` word (`k ≤ n`) yields its ancestor in
`binGen k`. -/
theorem take_mem_binGen {z : List Bool} {n k : ℕ} (hz : z ∈ binGen n) (hk : k ≤ n) :
    z.take k ∈ binGen k := by rw [mem_binGen_iff] at hz ⊢; simp [hz, hk]

/-- Dropping the last bit of a generation-`(n + 1)` word yields its parent in `binGen n`. -/
theorem dropLast_mem_binGen {z : List Bool} {n : ℕ} (hz : z ∈ binGen (n + 1)) :
    z.dropLast ∈ binGen n := by rw [mem_binGen_iff] at hz ⊢; simp [hz]

/-- Concatenating `z ∈ binGen m` and `y ∈ binGen k` produces a word in `binGen (m + k)`. -/
theorem append_mem_binGen {z y : List Bool} {m k : ℕ} (hz : z ∈ binGen m) (hy : y ∈ binGen k) :
    z ++ y ∈ binGen (m + k) := by rw [mem_binGen_iff] at hz hy ⊢; simp [hz, hy]

/-- The finite binary subtree $\bigcup_{n=0}^N \mathbb{T}^{(n)}$ consisting of all binary words of
length at most `N`. -/
def binSubtree (N : ℕ) : Finset (List Bool) := (Finset.range (N + 1)).biUnion binGen

/-- Unfolding identity for `binSubtree`. -/
theorem binSubtree_def (N : ℕ) : binSubtree N = (Finset.range (N + 1)).biUnion binGen := by rfl

/-- A word belongs to `binSubtree N` if and only if its length is at most `N`. -/
@[simp, grind =]
theorem mem_binSubtree_iff {w : List Bool} {N : ℕ} : w ∈ binSubtree N ↔ w.length ≤ N := by
  rw [binSubtree_def, Finset.mem_biUnion]
  refine ⟨fun ⟨n, hn, hw⟩ ↦ ?_, fun hw ↦ ⟨w.length, Finset.mem_range.mpr (by omega), by simp⟩⟩
  rw [Finset.mem_range] at hn; rw [mem_binGen_iff] at hw; omega

/-- At horizon `0`, `binSubtree 0` contains only the root `[]`. -/
@[simp, grind =]
theorem binSubtree_zero : binSubtree 0 = {[]} := by ext w; simp [List.length_eq_zero_iff]

/-- Every generation `m ≤ N` is a subset of `binSubtree N`. -/
theorem binGen_subset_binSubtree {m N : ℕ} (hm : m ≤ N) : binGen m ⊆ binSubtree N :=
  fun _ hw ↦ mem_binSubtree_iff.mpr ((mem_binGen_iff.mp hw).trans_le hm)

/-! ### Binary integer valuation and lexicographic order -/

/-- Binary integer value $\sum_{k=0}^{|z|-1} 2^{|z|-1-k} z_k$ of a binary word `z : List Bool`,
read most-significant-bit first (`false ↦ 0`, `true ↦ 1`). -/
def binVal (z : List Bool) : ℕ := z.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0

/-- Unfolding identity for `binVal`. -/
theorem binVal_def (z : List Bool) :
    binVal z = z.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0 := by rfl

/-- The binary value of the empty word is `0`. -/
@[simp, grind =]
theorem binVal_nil : binVal [] = 0 := by rfl

private lemma foldl_binVal_eq (y : List Bool) (acc : ℕ) :
    y.foldl (fun a b ↦ 2 * a + if b then 1 else 0) acc = 2 ^ y.length * acc + binVal y := by
  induction y generalizing acc with
  | nil => simp [binVal_def]
  | cons b ys ih =>
    simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add, binVal_def] at ih ⊢
    rw [ih, ih (if b then 1 else 0), List.length_cons, Nat.pow_succ]; ring

/-- Prepending bit `b` adds `2 ^ z.length` when `b = true` and `0` when `b = false`. -/
@[simp, grind =]
theorem binVal_cons (b : Bool) (z : List Bool) :
    binVal (b :: z) = 2 ^ z.length * (if b then 1 else 0) + binVal z := by
  simpa [binVal_def] using foldl_binVal_eq z (if b then 1 else 0)

/-- Appending `y` shifts `binVal z` by `2 ^ y.length` and adds `binVal y`. -/
@[simp, grind =]
theorem binVal_append (z y : List Bool) :
    binVal (z ++ y) = 2 ^ y.length * binVal z + binVal y := by
  rw [binVal_def, List.foldl_append, ← binVal_def, foldl_binVal_eq]

/-- Appending a single bit `b` doubles `binVal z` and adds `1` if `b = true`. -/
theorem binVal_append_bool (z : List Bool) (b : Bool) :
    binVal (z ++ [b]) = 2 * binVal z + if b then 1 else 0 := by simp

/-- The binary value of any word `z` is strictly less than `2 ^ z.length`. -/
theorem binVal_lt_two_pow (z : List Bool) : binVal z < 2 ^ z.length := by
  induction z with
  | nil => simp
  | cons b zs ih => rw [binVal_cons, List.length_cons, Nat.pow_succ]; cases b <;> simp <;> omega

/-- Explicit positional sum representation of `binVal z` indexed by `Fin z.length`. -/
theorem binVal_sum_eq (z : List Bool) :
    binVal z = ∑ k : Fin z.length, 2 ^ (z.length - 1 - (k : ℕ)) * if z[k] then 1 else 0 := by
  induction z with
  | nil => simp
  | cons b zs ih =>
    rw [binVal_cons, ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Nat.sub_sub, Nat.add_comm]

private lemma lex_cons_same (b : Bool) (zs ys : List Bool) :
    List.Lex (fun u v : Bool ↦ !u && v) (b :: zs) (b :: ys) ↔
      List.Lex (fun u v : Bool ↦ !u && v) zs ys := by
  constructor
  · intro h
    cases h with
    | rel hr => cases b <;> simp at hr
    | cons h' => exact h'
  · exact List.Lex.cons

/-- For binary words of equal length, strict inequality of `binVal` coincides with the standard
lexicographic order induced by `false < true` (`fun a b ↦ !a && b`). -/
theorem binVal_lt_iff_lex {z y : List Bool} (hlen : z.length = y.length) :
    binVal z < binVal y ↔ List.Lex (fun a b : Bool ↦ !a && b) z y := by
  induction z generalizing y with
  | nil => cases y <;> simp_all
  | cons a zs ih =>
    cases y with
    | nil => simp at hlen
    | cons b ys =>
      have hlen' : zs.length = ys.length := by simpa using hlen
      have hzs := binVal_lt_two_pow zs
      have hys := binVal_lt_two_pow ys
      rw [hlen'] at hzs
      rw [binVal_cons, binVal_cons, hlen']
      cases a <;> cases b
      · rw [lex_cons_same]; simpa using ih hlen'
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one]
        exact ⟨fun _ ↦ List.Lex.rel rfl, fun _ ↦ by omega⟩
      · simp only [↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, zero_add]
        refine ⟨by omega, fun hlex ↦ ?_⟩
        cases hlex with
        | rel hr => simp at hr
      · rw [lex_cons_same]; simpa using ih hlen'

/-- Equal-length binary words have equal `binVal` if and only if they are identical. -/
theorem binVal_eq_iff_of_length_eq {z y : List Bool} (hlen : z.length = y.length) :
    binVal z = binVal y ↔ z = y := by
  induction z generalizing y with
  | nil => cases y <;> simp_all
  | cons a zs ih =>
    cases y with
    | nil => simp at hlen
    | cons b ys =>
      have hlen' : zs.length = ys.length := by simpa using hlen
      have hzs := binVal_lt_two_pow zs
      have hys := binVal_lt_two_pow ys
      rw [hlen'] at hzs
      rw [binVal_cons, binVal_cons, hlen']
      cases a <;> cases b <;> simp [ih hlen'] <;> omega

/-- `binVal` is injective on `binGen n`. -/
theorem binVal_injOn_binGen (n : ℕ) : Set.InjOn binVal (binGen n) := by
  intro z hz y hy hval
  rw [Finset.mem_coe, mem_binGen_iff] at hz hy
  exact (binVal_eq_iff_of_length_eq (hz.trans hy.symm)).mp hval

/-- `binVal` maps `binGen n` bijectively onto `Finset.range (2 ^ n)`. -/
@[simp, grind =]
theorem image_binVal_binGen (n : ℕ) : (binGen n).image binVal = Finset.range (2 ^ n) := by
  refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) ?_
  · rcases Finset.mem_image.mp hm with ⟨z, hz, rfl⟩
    rw [Finset.mem_range, ← mem_binGen_iff.mp hz]
    exact binVal_lt_two_pow z
  · rw [Finset.card_image_of_injOn (binVal_injOn_binGen n), card_binGen, Finset.card_range]

/-! ### Spread-out cost functionals -/

/-- Generation-$n$ spread-out cost
$W_n(h) = \frac{1}{2} \sum_{z \in \mathbb{T}^{(n)}} ((h(z0) - h(z))^2 + (h(z1) - h(z))^2)$
of a particle configuration `h : List Bool → ℝ`. -/
noncomputable def genSpreadCost (h : List Bool → ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ z ∈ binGen n, ((h (z ++ [false]) - h z) ^ 2 + (h (z ++ [true]) - h z) ^ 2)

/-- Unfolding identity for `genSpreadCost`. -/
theorem genSpreadCost_def (h : List Bool → ℝ) (n : ℕ) :
    genSpreadCost h n =
      (1 / 2 : ℝ) * ∑ z ∈ binGen n,
        ((h (z ++ [false]) - h z) ^ 2 + (h (z ++ [true]) - h z) ^ 2) := by rfl

/-- `genSpreadCost h n` is nonnegative. -/
theorem genSpreadCost_nonneg (h : List Bool → ℝ) (n : ℕ) : 0 ≤ genSpreadCost h n := by
  rw [genSpreadCost_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ ↦ by positivity)

/-- Translating all particle positions by a constant leaves `genSpreadCost` invariant. -/
@[simp]
theorem genSpreadCost_add_const (h : List Bool → ℝ) (c : ℝ) (n : ℕ) :
    genSpreadCost (fun z ↦ h z + c) n = genSpreadCost h n := by simp [genSpreadCost_def]

/-- A constant particle configuration has zero `genSpreadCost`. -/
@[simp]
theorem genSpreadCost_const (c : ℝ) (n : ℕ) : genSpreadCost (fun _ ↦ c) n = 0 := by
  simp [genSpreadCost_def]

/-- `genSpreadCost h n` equals half the sum of squared parent-to-child increments over
`binGen (n + 1)`. -/
theorem genSpreadCost_eq_half_sum_succ (h : List Bool → ℝ) (n : ℕ) :
    genSpreadCost h n = (1 / 2 : ℝ) * ∑ z ∈ binGen (n + 1), (h z - h z.dropLast) ^ 2 := by
  rw [sum_binGen_succ_append, genSpreadCost_def]; simp

/-- `genSpreadCost h n` depends only on values of `h` on words of length at most `n + 1`. -/
theorem genSpreadCost_congr {h g : List Bool → ℝ} {n : ℕ}
    (hfg : ∀ z, z.length ≤ n + 1 → h z = g z) :
    genSpreadCost h n = genSpreadCost g n := by
  rw [genSpreadCost_def, genSpreadCost_def]
  congr 1
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hlen : z.length = n := mem_binGen_iff.mp hz
  rw [hfg z (by omega), hfg (z ++ [false]) (by simp [hlen]), hfg (z ++ [true]) (by simp [hlen])]

/-- Cumulative spread-out cost $S_{\mathrm{spr}}(h, \mathbb{T}^{(N)}) = \sum_{n=0}^{N-1} W_n(h)$
up to time horizon `N`. -/
noncomputable def spreadCost (h : List Bool → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, genSpreadCost h n

/-- Unfolding identity for `spreadCost`. -/
theorem spreadCost_def (h : List Bool → ℝ) (N : ℕ) :
    spreadCost h N = ∑ n ∈ Finset.range N, genSpreadCost h n := by rfl

/-- At horizon `0`, `spreadCost` vanishes. -/
@[simp, grind =]
theorem spreadCost_zero (h : List Bool → ℝ) : spreadCost h 0 = 0 := by simp [spreadCost_def]

/-- Step recursion for `spreadCost`. -/
theorem spreadCost_succ (h : List Bool → ℝ) (N : ℕ) :
    spreadCost h (N + 1) = spreadCost h N + genSpreadCost h N :=
  Finset.sum_range_succ (genSpreadCost h) N

/-- `spreadCost` expressed as half the sum of squared parent increments over generations
`1 ≤ n ≤ N`. -/
theorem spreadCost_eq_half_sum_incr (h : List Bool → ℝ) (N : ℕ) :
    spreadCost h N =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 N, ∑ z ∈ binGen n, (h z - h z.dropLast) ^ 2 := by
  rw [spreadCost_def]
  simp_rw [genSpreadCost_eq_half_sum_succ, ← Finset.mul_sum]
  congr 1
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- `spreadCost h N` is nonnegative for every configuration `h` and horizon `N`. -/
theorem spreadCost_nonneg (h : List Bool → ℝ) (N : ℕ) : 0 ≤ spreadCost h N :=
  Finset.sum_nonneg fun n _ ↦ genSpreadCost_nonneg h n

/-- `spreadCost h` is monotone in the horizon `N`. -/
theorem spreadCost_mono (h : List Bool → ℝ) {M N : ℕ} (hMN : M ≤ N) :
    spreadCost h M ≤ spreadCost h N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
    fun n _ _ ↦ genSpreadCost_nonneg h n

/-- Translating all particle positions by a constant leaves `spreadCost` invariant. -/
@[simp]
theorem spreadCost_add_const (h : List Bool → ℝ) (c : ℝ) (N : ℕ) :
    spreadCost (fun z ↦ h z + c) N = spreadCost h N := by simp [spreadCost_def]

/-- A constant particle configuration has zero `spreadCost`. -/
@[simp]
theorem spreadCost_const (c : ℝ) (N : ℕ) : spreadCost (fun _ ↦ c) N = 0 := by simp [spreadCost_def]

/-- `spreadCost h N` depends only on values of `h` on words of length at most `N`. -/
theorem spreadCost_congr_of_length_le {h g : List Bool → ℝ} {N : ℕ}
    (hfg : ∀ z, z.length ≤ N → h z = g z) :
    spreadCost h N = spreadCost g N := by
  rw [spreadCost_def, spreadCost_def]
  refine Finset.sum_congr rfl fun n hn ↦ genSpreadCost_congr fun z hz ↦ hfg z ?_
  rw [Finset.mem_range] at hn
  omega

/-! ### Collision local time, repulsion cost, and total variational cost -/

/-- Generation-$n$ collision count $I_{n,\varepsilon}(h)$ counting ordered pairs of distinct
generation-$n$ particles within distance `ε`. -/
noncomputable def collisionCountAt (h : List Bool → ℝ) (ε : ℝ) (n : ℕ) : ℕ :=
  ∑ z ∈ binGen n, ∑ y ∈ binGen n, if z ≠ y ∧ |h z - h y| < ε then 1 else 0

/-- Unfolding identity for `collisionCountAt`. -/
theorem collisionCountAt_def (h : List Bool → ℝ) (ε : ℝ) (n : ℕ) :
    collisionCountAt h ε n =
      ∑ z ∈ binGen n, ∑ y ∈ binGen n, if z ≠ y ∧ |h z - h y| < ε then 1 else 0 := by rfl

/-- `collisionCountAt h ε n` equals the cardinality of the filtered product set of distinct
colliding pairs in `binGen n ×ˢ binGen n`. -/
theorem collisionCountAt_eq_card_filter (h : List Bool → ℝ) (ε : ℝ) (n : ℕ) :
    collisionCountAt h ε n =
      ((binGen n ×ˢ binGen n).filter (fun p ↦ p.1 ≠ p.2 ∧ |h p.1 - h p.2| < ε)).card := by
  rw [Finset.card_filter, Finset.sum_product, collisionCountAt_def]

/-- Generation `0` has a single particle, hence zero distinct colliding pairs. -/
@[simp, grind =]
theorem collisionCountAt_zero (h : List Bool → ℝ) (ε : ℝ) : collisionCountAt h ε 0 = 0 := by
  simp [collisionCountAt_def]

/-- When `ε ≤ 0`, strict distance `< ε` is impossible and `collisionCountAt` vanishes. -/
theorem collisionCountAt_of_nonpos {h : List Bool → ℝ} {ε : ℝ} (hε : ε ≤ 0) (n : ℕ) :
    collisionCountAt h ε n = 0 := by
  rw [collisionCountAt_def]
  refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  rw [ite_eq_right_iff]; rintro ⟨_, hlt⟩; linarith [abs_nonneg (h z - h y)]

/-- `collisionCountAt h ε n` vanishes if and only if all distinct particles in generation `n` are
separated by at least `ε`. -/
theorem collisionCountAt_eq_zero_iff {h : List Bool → ℝ} {ε : ℝ} {n : ℕ} :
    collisionCountAt h ε n = 0 ↔
      ∀ z ∈ binGen n, ∀ y ∈ binGen n, z ≠ y → ε ≤ |h z - h y| := by simp [collisionCountAt_def]

private lemma sum_binGen_ne_eq (n : ℕ) :
    (∑ z ∈ binGen n, ∑ y ∈ binGen n, if z ≠ y then 1 else 0) = 2 ^ n * (2 ^ n - 1) := by
  have hinner : ∀ z ∈ binGen n, (∑ y ∈ binGen n, if z ≠ y then 1 else 0) = 2 ^ n - 1 := by
    intro z hz; rw [← Finset.card_filter]
    have heq : (binGen n).filter (fun y ↦ z ≠ y) = (binGen n).erase z := by
      ext y; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]; exact and_comm
    rw [heq, Finset.card_erase_of_mem hz, card_binGen]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_binGen, smul_eq_mul]

/-- The number of ordered colliding pairs in generation `n` is at most $2^n (2^n - 1)$. -/
theorem collisionCountAt_le_mul_pred (h : List Bool → ℝ) (ε : ℝ) (n : ℕ) :
    collisionCountAt h ε n ≤ 2 ^ n * (2 ^ n - 1) := by
  rw [collisionCountAt_def, ← sum_binGen_ne_eq]
  refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with h₁ h₂ <;> simp_all

/-- For a constant configuration and `0 < ε`, every distinct ordered pair in generation `n`
collides, giving $2^n (2^n - 1)$ collisions. -/
theorem collisionCountAt_const (c : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    collisionCountAt (fun _ ↦ c) ε n = 2 ^ n * (2 ^ n - 1) := by
  rw [collisionCountAt_def, ← sum_binGen_ne_eq]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by simp [hε]

/-- Translating all particle positions by a constant leaves `collisionCountAt` invariant. -/
@[simp]
theorem collisionCountAt_add_const (h : List Bool → ℝ) (c ε : ℝ) (n : ℕ) :
    collisionCountAt (fun z ↦ h z + c) ε n = collisionCountAt h ε n := by
  simp [collisionCountAt_def]

/-- `collisionCountAt h ε n` depends only on values of `h` on `binGen n`. -/
theorem collisionCountAt_congr {h g : List Bool → ℝ} {ε : ℝ} {n : ℕ}
    (hfg : ∀ z ∈ binGen n, h z = g z) :
    collisionCountAt h ε n = collisionCountAt g ε n :=
  Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun y hy ↦ by rw [hfg z hz, hfg y hy]

/-- Total collision local time
$J_{N,\varepsilon}(h, \mathbb{T}^{(N)}) = \sum_{n=1}^N I_{n,\varepsilon}(h)$ up to horizon `N`. -/
noncomputable def totalCollisionTime (h : List Bool → ℝ) (ε : ℝ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 N, collisionCountAt h ε n

/-- Unfolding identity for `totalCollisionTime`. -/
theorem totalCollisionTime_def (h : List Bool → ℝ) (ε : ℝ) (N : ℕ) :
    totalCollisionTime h ε N = ∑ n ∈ Finset.Icc 1 N, collisionCountAt h ε n := by rfl

/-- At horizon `0`, `totalCollisionTime` vanishes. -/
@[simp, grind =]
theorem totalCollisionTime_zero (h : List Bool → ℝ) (ε : ℝ) : totalCollisionTime h ε 0 = 0 := by
  simp [totalCollisionTime_def]

/-- Step recursion for `totalCollisionTime`. -/
theorem totalCollisionTime_succ (h : List Bool → ℝ) (ε : ℝ) (N : ℕ) :
    totalCollisionTime h ε (N + 1) = totalCollisionTime h ε N + collisionCountAt h ε (N + 1) := by
  rw [totalCollisionTime_def, totalCollisionTime_def]
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), Nat.add_comm]

/-- Each single-generation collision count up to `N` is bounded by `totalCollisionTime h ε N`. -/
theorem collisionCountAt_le_totalCollisionTime (h : List Bool → ℝ) (ε : ℝ) {n N : ℕ}
    (hn : n ≤ N) : collisionCountAt h ε n ≤ totalCollisionTime h ε N := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hn_pos, hn⟩)

/-- Translating all particle positions by a constant leaves `totalCollisionTime` invariant. -/
@[simp]
theorem totalCollisionTime_add_const (h : List Bool → ℝ) (c ε : ℝ) (N : ℕ) :
    totalCollisionTime (fun z ↦ h z + c) ε N = totalCollisionTime h ε N := by
  simp [totalCollisionTime_def]

/-- `totalCollisionTime h ε N` depends only on values of `h` on words of length at most `N`. -/
theorem totalCollisionTime_congr_of_length_le {h g : List Bool → ℝ} {ε : ℝ} {N : ℕ}
    (hfg : ∀ z, z.length ≤ N → h z = g z) :
    totalCollisionTime h ε N = totalCollisionTime g ε N :=
  Finset.sum_congr rfl fun _ hn ↦ collisionCountAt_congr fun z hz ↦
    hfg z ((mem_binGen_iff.mp hz).trans_le (Finset.mem_Icc.mp hn).2)

/-- Repulsion cost $S_{\mathrm{rep}}(h, \mathbb{T}^{(N)}) = \beta J_{N,\varepsilon}$ at inverse
temperature `β` and interaction range `ε`. -/
noncomputable def repulsionCost (h : List Bool → ℝ) (β ε : ℝ) (N : ℕ) : ℝ :=
  β * (totalCollisionTime h ε N : ℝ)

/-- Unfolding identity for `repulsionCost`. -/
theorem repulsionCost_def (h : List Bool → ℝ) (β ε : ℝ) (N : ℕ) :
    repulsionCost h β ε N = β * (totalCollisionTime h ε N : ℝ) := by rfl

/-- At horizon `0`, `repulsionCost` vanishes. -/
@[simp, grind =]
theorem repulsionCost_zero (h : List Bool → ℝ) (β ε : ℝ) : repulsionCost h β ε 0 = 0 := by
  simp [repulsionCost_def]

/-- For `0 ≤ β`, `repulsionCost h β ε N` is nonnegative. -/
theorem repulsionCost_nonneg (h : List Bool → ℝ) {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) (N : ℕ) :
    0 ≤ repulsionCost h β ε N := by rw [repulsionCost_def]; positivity

/-- Translating all particle positions by a constant leaves `repulsionCost` invariant. -/
@[simp]
theorem repulsionCost_add_const (h : List Bool → ℝ) (c β ε : ℝ) (N : ℕ) :
    repulsionCost (fun z ↦ h z + c) β ε N = repulsionCost h β ε N := by simp [repulsionCost_def]

/-- `repulsionCost h β ε N` depends only on values of `h` on words of length at most `N`. -/
theorem repulsionCost_congr_of_length_le {h g : List Bool → ℝ} {β ε : ℝ} {N : ℕ}
    (hfg : ∀ z, z.length ≤ N → h z = g z) :
    repulsionCost h β ε N = repulsionCost g β ε N := by
  rw [repulsionCost_def, repulsionCost_def, totalCollisionTime_congr_of_length_le hfg]

/-- Total variational cost $S(h, \mathbb{T}^{(N)}) = S_{\mathrm{spr}} + S_{\mathrm{rep}}$ up to
horizon `N`. -/
noncomputable def totalCost (h : List Bool → ℝ) (β ε : ℝ) (N : ℕ) : ℝ :=
  spreadCost h N + repulsionCost h β ε N

/-- Unfolding identity for `totalCost`. -/
theorem totalCost_def (h : List Bool → ℝ) (β ε : ℝ) (N : ℕ) :
    totalCost h β ε N = spreadCost h N + repulsionCost h β ε N := by rfl

/-- At horizon `0`, `totalCost` vanishes. -/
@[simp, grind =]
theorem totalCost_zero (h : List Bool → ℝ) (β ε : ℝ) : totalCost h β ε 0 = 0 := by
  simp [totalCost_def]

/-- For `0 ≤ β`, `totalCost h β ε N` is nonnegative. -/
theorem totalCost_nonneg (h : List Bool → ℝ) {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) (N : ℕ) :
    0 ≤ totalCost h β ε N := add_nonneg (spreadCost_nonneg h N) (repulsionCost_nonneg h hβ ε N)

/-- For `0 ≤ β`, `spreadCost h N` is bounded above by `totalCost h β ε N`. -/
theorem spreadCost_le_totalCost (h : List Bool → ℝ) {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) (N : ℕ) :
    spreadCost h N ≤ totalCost h β ε N := le_add_of_nonneg_right (repulsionCost_nonneg h hβ ε N)

/-- `repulsionCost h β ε N` is bounded above by `totalCost h β ε N`. -/
theorem repulsionCost_le_totalCost (h : List Bool → ℝ) (β ε : ℝ) (N : ℕ) :
    repulsionCost h β ε N ≤ totalCost h β ε N := le_add_of_nonneg_left (spreadCost_nonneg h N)

/-- Translating all particle positions by a constant leaves `totalCost` invariant. -/
@[simp]
theorem totalCost_add_const (h : List Bool → ℝ) (c β ε : ℝ) (N : ℕ) :
    totalCost (fun z ↦ h z + c) β ε N = totalCost h β ε N := by simp [totalCost_def]

/-- `totalCost h β ε N` depends only on values of `h` on words of length at most `N`. -/
theorem totalCost_congr_of_length_le {h g : List Bool → ℝ} {β ε : ℝ} {N : ℕ}
    (hfg : ∀ z, z.length ≤ N → h z = g z) :
    totalCost h β ε N = totalCost g β ε N := by
  rw [totalCost_def, totalCost_def, spreadCost_congr_of_length_le hfg,
    repulsionCost_congr_of_length_le hfg]

/-! ### Spatial spread length $L_N$ -/

/-- Spatial spread length
$L_N = \max_{z \in \mathbb{T}^{(N)}} h(z) - \min_{z \in \mathbb{T}^{(N)}} h(z)$
of the particle positions at generation `N`. -/
noncomputable def spreadLength (h : List Bool → ℝ) (N : ℕ) : ℝ :=
  ((binGen N).image h).max' ((binGen_nonempty N).image h) -
    ((binGen N).image h).min' ((binGen_nonempty N).image h)

/-- Unfolding identity for `spreadLength`. -/
theorem spreadLength_def (h : List Bool → ℝ) (N : ℕ) :
    spreadLength h N =
      ((binGen N).image h).max' ((binGen_nonempty N).image h) -
        ((binGen N).image h).min' ((binGen_nonempty N).image h) := by rfl

/-- At horizon `0`, the single root particle has spread length `0`. -/
@[simp, grind =]
theorem spreadLength_zero (h : List Bool → ℝ) : spreadLength h 0 = 0 := by simp [spreadLength_def]

/-- `spreadLength h N` is nonnegative. -/
theorem spreadLength_nonneg (h : List Bool → ℝ) (N : ℕ) : 0 ≤ spreadLength h N :=
  sub_nonneg.mpr (Finset.min'_le_max' _ _)

/-- Any two generation-`N` particles lie at distance at most `spreadLength h N`. -/
theorem abs_sub_le_spreadLength (h : List Bool → ℝ) {N : ℕ} {z y : List Bool}
    (hz : z ∈ binGen N) (hy : y ∈ binGen N) :
    |h z - h y| ≤ spreadLength h N := by
  rw [spreadLength_def]
  have hmem_z : h z ∈ (binGen N).image h := Finset.mem_image_of_mem h hz
  have hmem_y : h y ∈ (binGen N).image h := Finset.mem_image_of_mem h hy
  have hz_le := Finset.le_max' _ _ hmem_z
  have hz_ge := Finset.min'_le _ _ hmem_z
  have hy_le := Finset.le_max' _ _ hmem_y
  have hy_ge := Finset.min'_le _ _ hmem_y
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- There exist generation-`N` particles realizing `spreadLength h N` as `h z - h y`. -/
theorem exists_sub_eq_spreadLength (h : List Bool → ℝ) (N : ℕ) :
    ∃ z ∈ binGen N, ∃ y ∈ binGen N, h z - h y = spreadLength h N := by
  rcases Finset.mem_image.mp (Finset.max'_mem _ ((binGen_nonempty N).image h)) with ⟨z, hz, hzv⟩
  rcases Finset.mem_image.mp (Finset.min'_mem _ ((binGen_nonempty N).image h)) with ⟨y, hy, hyv⟩
  exact ⟨z, hz, y, hy, by rw [spreadLength_def, ← hzv, ← hyv]⟩

/-- Translating all particle positions by a constant leaves `spreadLength` invariant. -/
@[simp]
theorem spreadLength_add_const (h : List Bool → ℝ) (c : ℝ) (N : ℕ) :
    spreadLength (fun z ↦ h z + c) N = spreadLength h N := by
  refine le_antisymm ?_ ?_
  · rcases exists_sub_eq_spreadLength (fun z ↦ h z + c) N with ⟨z, hz, y, hy, heq⟩
    linarith [le_abs_self (h z - h y), abs_sub_le_spreadLength h hz hy]
  · rcases exists_sub_eq_spreadLength h N with ⟨z, hz, y, hy, heq⟩
    linarith [le_abs_self ((h z + c) - (h y + c)),
      abs_sub_le_spreadLength (fun w ↦ h w + c) hz hy]

/-- `spreadLength h N` depends only on values of `h` on `binGen N`. -/
theorem spreadLength_congr {h g : List Bool → ℝ} {N : ℕ}
    (hfg : ∀ z ∈ binGen N, h z = g z) :
    spreadLength h N = spreadLength g N := by
  have himg : (binGen N).image h = (binGen N).image g := Finset.image_congr hfg
  simp_rw [spreadLength_def, himg]

/-! ### Path Cauchy–Schwarz displacement bound -/

/-- Each single-step squared increment from `w ∈ binGen m` to `w ++ [b]` is at most
`2 * genSpreadCost h m`. -/
theorem sq_sub_append_bool_le_two_mul_genSpreadCost (h : List Bool → ℝ) {w : List Bool} {m : ℕ}
    (hw : w ∈ binGen m) (b : Bool) :
    (h (w ++ [b]) - h w) ^ 2 ≤ 2 * genSpreadCost h m := by
  have hsingle : (h (w ++ [false]) - h w) ^ 2 + (h (w ++ [true]) - h w) ^ 2 ≤
      ∑ z ∈ binGen m, ((h (z ++ [false]) - h z) ^ 2 + (h (z ++ [true]) - h z) ^ 2) :=
    Finset.single_le_sum
      (f := fun z ↦ (h (z ++ [false]) - h z) ^ 2 + (h (z ++ [true]) - h z) ^ 2)
      (fun z _ ↦ by positivity) hw
  rw [genSpreadCost_def]
  cases b
  · nlinarith [sq_nonneg (h (w ++ [true]) - h w)]
  · nlinarith [sq_nonneg (h (w ++ [false]) - h w)]

private lemma sq_sub_root_le_two_mul_spreadCost_length (h : List Bool → ℝ) (z : List Bool) :
    (h z - h []) ^ 2 ≤ 2 * (z.length : ℝ) * spreadCost h z.length := by
  induction z using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    have hw : w ∈ binGen w.length := mem_binGen_iff.mpr rfl
    have hstep := sq_sub_append_bool_le_two_mul_genSpreadCost h hw b
    have hsucc := spreadCost_succ h w.length
    simp only [List.length_append, List.length_singleton]
    rcases Nat.eq_zero_or_pos w.length with hzero | hm_pos
    · have hnil : w = [] := List.length_eq_zero_iff.mp hzero
      subst hnil
      simp only [List.length_nil, zero_add, Nat.cast_one, mul_one] at hsucc ⊢
      rw [hsucc, spreadCost_zero, zero_add]
      exact hstep
    · have hm_real : (0 : ℝ) < (w.length : ℝ) := Nat.cast_pos.mpr hm_pos
      push_cast
      refine le_of_mul_le_mul_left ?_ hm_real
      have hid : (w.length : ℝ) * (h (w ++ [b]) - h []) ^ 2 ≤
          ((w.length : ℝ) + 1) * ((h w - h []) ^ 2 +
            (w.length : ℝ) * (h (w ++ [b]) - h w) ^ 2) := by
        have hsq := sq_nonneg ((h w - h []) - (w.length : ℝ) * (h (w ++ [b]) - h w))
        have hring : ((w.length : ℝ) + 1) * ((h w - h []) ^ 2 +
            (w.length : ℝ) * (h (w ++ [b]) - h w) ^ 2) -
          (w.length : ℝ) * (h (w ++ [b]) - h []) ^ 2 =
          ((h w - h []) - (w.length : ℝ) * (h (w ++ [b]) - h w)) ^ 2 := by ring
        linarith
      have hsum : (h w - h []) ^ 2 + (w.length : ℝ) * (h (w ++ [b]) - h w) ^ 2 ≤
          2 * (w.length : ℝ) * (spreadCost h w.length + genSpreadCost h w.length) := by
        have hmul := mul_le_mul_of_nonneg_left hstep hm_real.le
        linarith
      calc (w.length : ℝ) * (h (w ++ [b]) - h []) ^ 2
          ≤ ((w.length : ℝ) + 1) *
              (2 * (w.length : ℝ) * (spreadCost h w.length + genSpreadCost h w.length)) :=
            hid.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
        _ = (w.length : ℝ) * (2 * ((w.length : ℝ) + 1) * spreadCost h (w.length + 1)) := by
            rw [hsucc]; ring

/-- Squared displacement from the root `[]` for `z ∈ binGen n` (`n ≤ N`) is bounded by
`2 * N * spreadCost h N`. -/
theorem sq_sub_root_le_two_mul_spreadCost (h : List Bool → ℝ) {z : List Bool} {n N : ℕ}
    (hz : z ∈ binGen n) (hn : n ≤ N) :
    (h z - h []) ^ 2 ≤ 2 * (N : ℝ) * spreadCost h N := by
  have hlen : z.length = n := mem_binGen_iff.mp hz
  have h1 := sq_sub_root_le_two_mul_spreadCost_length h z
  rw [hlen] at h1
  have hmono := spreadCost_mono h hn
  have hnn := spreadCost_nonneg h n
  have hn_cast : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
  nlinarith

/-- Path Cauchy–Schwarz inequality: for any `z ∈ binGen n` with `n ≤ N`,
$|h(z) - h([])| \le \sqrt{2 N \, S_{\mathrm{spr}}(h, \mathbb{T}^{(N)})}$. -/
theorem abs_sub_root_le_sqrt_two_mul_spreadCost (h : List Bool → ℝ) {z : List Bool} {n N : ℕ}
    (hz : z ∈ binGen n) (hn : n ≤ N) :
    |h z - h []| ≤ √(2 * (N : ℝ) * spreadCost h N) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_sub_root_le_two_mul_spreadCost h hz hn)

/-! ### Global cost minimizers and existence of a rooted minimizer -/

/-- A particle configuration `h` globally minimizes `totalCost · β ε N` over all configurations
`g : List Bool → ℝ`. -/
def IsCostMinimizer (h : List Bool → ℝ) (β ε : ℝ) (N : ℕ) : Prop :=
  ∀ g : List Bool → ℝ, totalCost h β ε N ≤ totalCost g β ε N

/-- Unfolding identity for `IsCostMinimizer`. -/
theorem isCostMinimizer_def (h : List Bool → ℝ) (β ε : ℝ) (N : ℕ) :
    IsCostMinimizer h β ε N = ∀ g : List Bool → ℝ, totalCost h β ε N ≤ totalCost g β ε N := by
  rfl

/-- Logical characterization of `IsCostMinimizer`. -/
@[simp, grind =]
theorem isCostMinimizer_iff {h : List Bool → ℝ} {β ε : ℝ} {N : ℕ} :
    IsCostMinimizer h β ε N ↔ ∀ g : List Bool → ℝ, totalCost h β ε N ≤ totalCost g β ε N := by
  rfl

/-- Shifting a cost minimizer by a constant preserves global optimality. -/
theorem IsCostMinimizer.add_const {h : List Bool → ℝ} {β ε : ℝ} {N : ℕ}
    (hmin : IsCostMinimizer h β ε N) (c : ℝ) :
    IsCostMinimizer (fun z ↦ h z + c) β ε N := by
  intro g; rw [totalCost_add_const]; exact hmin g

/-- Cost minimization depends only on the configuration values on words of length at most `N`. -/
theorem IsCostMinimizer.congr_of_length_le {h h' : List Bool → ℝ} {β ε : ℝ} {N : ℕ}
    (hmin : IsCostMinimizer h β ε N) (hfg : ∀ z, z.length ≤ N → h z = h' z) :
    IsCostMinimizer h' β ε N := by
  intro g; rw [← totalCost_congr_of_length_le hfg]; exact hmin g

private noncomputable def extendSubtree {N : ℕ} (u : binSubtree N → ℝ) : List Bool → ℝ :=
  fun z ↦ if hz : z ∈ binSubtree N then u ⟨z, hz⟩ else 0

private lemma extendSubtree_apply_of_length_le {N : ℕ} (u : binSubtree N → ℝ) {z : List Bool}
    (hz : z.length ≤ N) :
    extendSubtree u z = u ⟨z, mem_binSubtree_iff.mpr hz⟩ := by
  simp [extendSubtree, mem_binSubtree_iff.mpr hz]

private lemma continuous_extendSubtree_eval {N : ℕ} (z : List Bool) :
    Continuous (fun u : binSubtree N → ℝ ↦ extendSubtree u z) := by
  by_cases hz : z ∈ binSubtree N
  · have heq : (fun u : binSubtree N → ℝ ↦ extendSubtree u z) =
        fun u ↦ u (⟨z, hz⟩ : binSubtree N) := by
      ext u; simp [extendSubtree, hz]
    rw [heq]; exact continuous_apply (⟨z, hz⟩ : binSubtree N)
  · have heq : (fun u : binSubtree N → ℝ ↦ extendSubtree u z) = fun _ ↦ 0 := by
      ext u; simp [extendSubtree, hz]
    rw [heq]; exact continuous_const

private lemma lowerSemicontinuous_totalCost_extendSubtree (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) :
    LowerSemicontinuous (fun u : binSubtree N → ℝ ↦ totalCost (extendSubtree u) β ε N) := by
  have hlsc_spr :
      LowerSemicontinuous (fun u : binSubtree N → ℝ ↦ spreadCost (extendSubtree u) N) := by
    have heq_spr : (fun u : binSubtree N → ℝ ↦ spreadCost (extendSubtree u) N) =
        fun u ↦ ∑ n ∈ Finset.range N, ∑ z ∈ binGen n, (1 / 2 : ℝ) *
          (((extendSubtree u (z ++ [false]) - extendSubtree u z) ^ 2) +
            ((extendSubtree u (z ++ [true]) - extendSubtree u z) ^ 2)) := by
      ext u
      simp [spreadCost_def, genSpreadCost_def, Finset.mul_sum]
    rw [heq_spr]
    refine lowerSemicontinuous_sum fun n _ ↦ lowerSemicontinuous_sum fun z _ ↦
      Continuous.lowerSemicontinuous (continuous_const.mul ?_)
    exact (((continuous_extendSubtree_eval (z ++ [false])).sub
      (continuous_extendSubtree_eval z)).pow 2).add
      (((continuous_extendSubtree_eval (z ++ [true])).sub
        (continuous_extendSubtree_eval z)).pow 2)
  have hlsc_rep :
      LowerSemicontinuous (fun u : binSubtree N → ℝ ↦ repulsionCost (extendSubtree u) β ε N) := by
    have heq : (fun u : binSubtree N → ℝ ↦ repulsionCost (extendSubtree u) β ε N) =
        fun u ↦ ∑ n ∈ Finset.Icc 1 N, ∑ z ∈ binGen n, ∑ y ∈ binGen n,
          Set.indicator {v : binSubtree N → ℝ |
            z ≠ y ∧ |extendSubtree v z - extendSubtree v y| < ε} (fun _ ↦ β) u := by
      ext u
      simp only [repulsionCost_def, totalCollisionTime_def, collisionCountAt_def,
        Nat.cast_sum, Finset.mul_sum, Set.indicator_apply]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun z _ ↦
        Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h₁ : z ≠ y ∧ |extendSubtree u z - extendSubtree u y| < ε <;> simp [h₁]
    rw [heq]
    refine lowerSemicontinuous_sum fun n _ ↦ lowerSemicontinuous_sum fun z _ ↦
      lowerSemicontinuous_sum fun y _ ↦ ?_
    have hopen : IsOpen {v : binSubtree N → ℝ |
        z ≠ y ∧ |extendSubtree v z - extendSubtree v y| < ε} :=
      isOpen_const.inter (isOpen_lt
        ((continuous_extendSubtree_eval z).sub (continuous_extendSubtree_eval y)).abs
        continuous_const)
    exact hopen.lowerSemicontinuous_indicator hβ
  exact hlsc_spr.add hlsc_rep

/-- For every horizon `N` and `0 ≤ β`, there exists a rooted particle configuration `h` (`h [] = 0`)
that globally minimizes `totalCost · β ε N`. -/
theorem exists_isCostMinimizer_root_zero (N : ℕ) {β ε : ℝ} (hβ : 0 ≤ β) :
    ∃ h : List Bool → ℝ, h [] = 0 ∧ IsCostMinimizer h β ε N := by
  let F : (binSubtree N → ℝ) → ℝ := fun u ↦ totalCost (extendSubtree u) β ε N
  let C₀ : ℝ := F 0
  let R : ℝ := √(2 * (N : ℝ) * C₀)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let K : Set (binSubtree N → ℝ) :=
    Set.pi Set.univ fun v ↦ if (v : List Bool) = [] then Set.Icc 0 0 else Set.Icc (-R) R
  have hK_compact : IsCompact K :=
    isCompact_univ_pi fun v ↦ by split_ifs <;> exact isCompact_Icc
  have h0_mem : (0 : binSubtree N → ℝ) ∈ K := by
    intro v _; dsimp only; split_ifs <;> simp [hR]
  have hlsc : LowerSemicontinuousOn F K :=
    (lowerSemicontinuous_totalCost_extendSubtree N hβ ε).lowerSemicontinuousOn K
  obtain ⟨u, huK, hu_min⟩ := hlsc.exists_isMinOn ⟨0, h0_mem⟩ hK_compact
  refine ⟨extendSubtree u, ?_, ?_⟩
  · have hroot_mem : ([] : List Bool) ∈ binSubtree N := mem_binSubtree_iff.mpr (Nat.zero_le N)
    have hu_root := huK ⟨[], hroot_mem⟩ (Set.mem_univ _)
    simp only [↓reduceIte, Set.mem_Icc] at hu_root
    rw [extendSubtree_apply_of_length_le u (z := []) (by simp)]
    linarith
  · rw [isCostMinimizer_iff]
    intro g
    let g' : List Bool → ℝ := fun z ↦ g z - g []
    have hg'_eq : totalCost g' β ε N = totalCost g β ε N := by
      simp [g', sub_eq_add_neg]
    rw [← hg'_eq]
    by_cases hle : totalCost g' β ε N ≤ C₀
    · let r : binSubtree N → ℝ := fun v ↦ g' v.1
      have hrK : r ∈ K := by
        intro v _
        dsimp only
        split_ifs with hv
        · simp [r, g', hv]
        · rw [Set.mem_Icc, ← abs_le]
          have hv_len : v.1.length ≤ N := mem_binSubtree_iff.mp v.2
          have hv_gen : v.1 ∈ binGen v.1.length := mem_binGen_iff.mpr rfl
          have habs := abs_sub_root_le_sqrt_two_mul_spreadCost g' hv_gen hv_len
          have hg'_root : g' [] = 0 := sub_self (g [])
          rw [hg'_root, sub_zero] at habs
          have hspr_le : spreadCost g' N ≤ C₀ :=
            (spreadCost_le_totalCost g' hβ ε N).trans hle
          refine habs.trans (Real.sqrt_le_sqrt ?_)
          nlinarith
      have hmin_r : F u ≤ F r := hu_min hrK
      have hFr : F r = totalCost g' β ε N :=
        totalCost_congr_of_length_le fun z hz ↦ by simp [r, extendSubtree_apply_of_length_le _ hz]
      exact hFr ▸ hmin_r
    · push Not at hle
      exact (hu_min h0_mem).trans hle.le

/-! ### Concrete non-vacuity and benchmark checks -/

/-- At horizon `N = 1` with `β = 1` and `ε = 1`, the identically zero configuration incurs zero
spread cost and `2` ordered collisions, for a total cost of `2`. -/
theorem totalCost_zero_config_one : totalCost (fun _ ↦ 0) 1 1 1 = 2 := by
  rw [totalCost_def, spreadCost_const, repulsionCost_def, totalCollisionTime_def]
  have hIcc : Finset.Icc 1 1 = {1} := rfl
  rw [hIcc, Finset.sum_singleton, collisionCountAt_const 0 zero_lt_one 1]
  norm_num

/-- Concrete inhabitation of a rooted global cost minimizer at horizon `N = 2`, `β = 1`, `ε = 1`. -/
theorem exists_isCostMinimizer_root_zero_two :
    ∃ h : List Bool → ℝ, h [] = 0 ∧ IsCostMinimizer h 1 1 2 :=
  exists_isCostMinimizer_root_zero 2 (show (0 : ℝ) ≤ 1 by norm_num)

/-- Non-degeneracy witness: at `N = 1`, `β = 1`, `ε = 1`, there exists a rooted global cost
minimizer whose generation-`1` particles have strictly positive spatial spread (`0 < L_1`). -/
theorem exists_isCostMinimizer_root_zero_pos_spreadLength :
    ∃ h : List Bool → ℝ, h [] = 0 ∧ IsCostMinimizer h 1 1 1 ∧ 0 < spreadLength h 1 := by
  obtain ⟨h, hroot, hmin⟩ := exists_isCostMinimizer_root_zero 1 (show (0 : ℝ) ≤ 1 by norm_num)
  refine ⟨h, hroot, hmin, ?_⟩
  let g : List Bool → ℝ := fun z ↦
    if z = [false] then -(1 / 2 : ℝ) else if z = [true] then 1 / 2 else 0
  have h1 : binGen 1 = {[false], [true]} := by
    ext w; rw [mem_binGen_iff]
    cases w with
    | nil => simp
    | cons b ws => cases ws <;> cases b <;> simp
  have hg_cost : totalCost g 1 1 1 = 1 / 4 := by
    have hspr : spreadCost g 1 = 1 / 4 := by
      rw [spreadCost_def, Finset.sum_range_one, genSpreadCost_def, binGen_zero,
        Finset.sum_singleton]
      norm_num [g]
    have hcol : collisionCountAt g 1 1 = 0 := by
      rw [collisionCountAt_eq_zero_iff, h1]
      intro z hz y hy hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz hy
      rcases hz with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact False.elim (hne rfl) | norm_num [g]
    rw [totalCost_def, hspr, repulsionCost_def, totalCollisionTime_def]
    have hIcc : Finset.Icc 1 1 = {1} := rfl
    rw [hIcc, Finset.sum_singleton, hcol]; norm_num
  have hle : totalCost h 1 1 1 ≤ 1 / 4 := (hmin g).trans_eq hg_cost
  by_contra hnot
  have hlen_zero : spreadLength h 1 = 0 :=
    le_antisymm (not_lt.mp hnot) (spreadLength_nonneg h 1)
  have hf_mem : [false] ∈ binGen 1 := by simp
  have ht_mem : [true] ∈ binGen 1 := by simp
  have habs : |h [false] - h [true]| ≤ 0 := by
    simpa [hlen_zero] using abs_sub_le_spreadLength h hf_mem ht_mem
  have heq_ft : h [false] = h [true] := sub_eq_zero.mp (abs_nonpos_iff.mp habs)
  have hcol_h : collisionCountAt h 1 1 = 2 := by
    have hcongr : collisionCountAt h 1 1 = collisionCountAt (fun _ ↦ h [false]) 1 1 := by
      refine collisionCountAt_congr fun z hz ↦ ?_
      rw [h1] at hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · rfl
      · rw [Finset.mem_singleton.mp hz', heq_ft]
    rw [hcongr, collisionCountAt_const (h [false]) zero_lt_one 1]; norm_num
  have hrep_h : repulsionCost h 1 1 1 = 2 := by
    rw [repulsionCost_def, totalCollisionTime_def]
    have hIcc : Finset.Icc 1 1 = {1} := rfl
    rw [hIcc, Finset.sum_singleton, hcol_h]; norm_num
  linarith [hrep_h ▸ repulsionCost_le_totalCost h 1 1 1]

end Papers.arxiv_2407_15533
