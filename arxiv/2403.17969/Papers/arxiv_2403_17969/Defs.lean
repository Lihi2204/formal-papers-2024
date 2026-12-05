module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arafat Islam, Md. Imtiaz Habib, "Antimagic
   Labeling of Graphs Using Prime Numbers", arXiv:2403.17969 (v1),
   https://arxiv.org/abs/2403.17969. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Core Definitions, Prime Enumeration, and Conjecture 1 for `arxiv-2403.17969`

Formalizes the foundational definitions, prime-number generator (Algorithms 1 and 2), graph
prime-antimagic predicates, small-graph base obstructions, and Conjecture 1 from Arafat Islam and
Md. Imtiaz Habib, *Antimagic Labeling of Graphs Using Prime Numbers* (`arXiv:2403.17969v1`).

## Main declarations

- **Indexed primes and Algorithms 1–2 (`template.tex:147–200`)**:
  `Papers.«arxiv-2403.17969».nthPrime`, `Papers.«arxiv-2403.17969».generatePrimes`,
  `Papers.«arxiv-2403.17969».generatePrimes_getElem`,
  `Papers.«arxiv-2403.17969».generatePrimesPBT`.
- **Prime antimagic labelings (§1–§3, `template.tex:47,84`)**:
  `Papers.«arxiv-2403.17969».IsPrimeEdgeLabeling`,
  `Papers.«arxiv-2403.17969».IsPrimeAntimagicLabeling`,
  `Papers.«arxiv-2403.17969».IsConsecutivePrimeEdgeLabeling`,
  `Papers.«arxiv-2403.17969».IsConsecutivePrimeAntimagicLabeling`,
  `Papers.«arxiv-2403.17969».IsPrimeAntimagic`,
  `Papers.«arxiv-2403.17969».IsConsecutivePrimeAntimagic`.
- **Conjecture 1 (`template.tex:109–111`) and small-graph checks**:
  `Papers.«arxiv-2403.17969».PrimeAntimagicConjectureConnected`,
  `Papers.«arxiv-2403.17969».ConsecutivePrimeAntimagicConjectureConnected`,
  `Papers.«arxiv-2403.17969».PrimeAntimagicConjectureLiteral`,
  `Papers.«arxiv-2403.17969».not_primeAntimagicConjectureLiteral`,
  `Papers.«arxiv-2403.17969».not_isPrimeAntimagic_completeGraph_fin_two`,
  `Papers.«arxiv-2403.17969».isConsecutivePrimeAntimagic_pathGraph_three`,
  `Papers.«arxiv-2403.17969».isConsecutivePrimeAntimagic_completeGraph_three`.

## Source correspondence

- `template.tex` (`arXiv:2403.17969v1`):
  - Abstract (`template.tex:47`) & §2–3 (`template.tex:72–104`): prime edge labelings and
    prime antimagicness.
  - §4 Conjecture 1 (`template.tex:109–111`): `PrimeAntimagicConjectureConnected`,
    `ConsecutivePrimeAntimagicConjectureConnected`, `PrimeAntimagicConjectureLiteral`, and
    disproof `not_primeAntimagicConjectureLiteral` (via $K_2 \sqcup K_1$ and $E_3$, since the
    literal statement omits connectedness; see `README.md` §1).
  - §5.1.1–5.1.2 Algorithms 1–2 (`template.tex:147–200`): `generatePrimes`, `generatePrimesPBT`,
    and equivalence with `nthPrime`.
-/

public section

namespace Papers.arxiv_2403_17969

/-! ### 1. Indexed Primes and Prime Generation (Algorithms 1 & 2) -/

section Primes

/-- The `i`-th prime number (`0`-indexed: `0 ↦ 2, 1 ↦ 3, 2 ↦ 5, ...`). -/
noncomputable def nthPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

lemma nthPrime_def (i : ℕ) : nthPrime i = Nat.nth Nat.Prime i := by
  unfold nthPrime; rfl

@[simp] lemma nthPrime_zero : nthPrime 0 = 2 := by
  rw [nthPrime_def, Nat.nth_prime_zero_eq_two]

@[simp] lemma nthPrime_one : nthPrime 1 = 3 := by
  rw [nthPrime_def, Nat.nth_prime_one_eq_three]

@[simp] lemma nthPrime_two : nthPrime 2 = 5 := by
  rw [nthPrime_def, Nat.nth_prime_two_eq_five]

@[simp] lemma nthPrime_three : nthPrime 3 = 7 := by
  rw [nthPrime_def, Nat.nth_prime_three_eq_seven]

@[simp] lemma nthPrime_four : nthPrime 4 = 11 := by
  rw [nthPrime_def, Nat.nth_prime_four_eq_eleven]

/-- Every `nthPrime i` is prime. -/
theorem prime_nthPrime (i : ℕ) : (nthPrime i).Prime := by
  rw [nthPrime_def]; exact Nat.prime_nth_prime i

/-- `nthPrime` is strictly increasing. -/
theorem nthPrime_strictMono : StrictMono nthPrime := fun _ _ hij ↦ by
  rw [nthPrime_def, nthPrime_def]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hij

/-- `nthPrime` is injective. -/
theorem nthPrime_injective : Function.Injective nthPrime :=
  nthPrime_strictMono.injective

@[simp, grind =] lemma nthPrime_inj {i j : ℕ} : nthPrime i = nthPrime j ↔ i = j :=
  nthPrime_injective.eq_iff

@[simp, grind =] lemma nthPrime_lt_nthPrime_iff {i j : ℕ} :
    nthPrime i < nthPrime j ↔ i < j :=
  nthPrime_strictMono.lt_iff_lt

@[simp, grind =] lemma nthPrime_le_nthPrime_iff {i j : ℕ} :
    nthPrime i ≤ nthPrime j ↔ i ≤ j :=
  nthPrime_strictMono.le_iff_le

/-- Every `nthPrime i` is at least `2`. -/
theorem two_le_nthPrime (i : ℕ) : 2 ≤ nthPrime i := (prime_nthPrime i).two_le

/-- Every `nthPrime i` for `i ≥ 1` is at least `3`. -/
theorem three_le_nthPrime {i : ℕ} (hi : 1 ≤ i) : 3 ≤ nthPrime i := by
  calc
    3 = nthPrime 1 := nthPrime_one.symm
    _ ≤ nthPrime i := nthPrime_le_nthPrime_iff.mpr hi

/-- Every `nthPrime i` for `i ≥ 3` is strictly greater than `5`. -/
theorem five_lt_nthPrime {i : ℕ} (hi : 3 ≤ i) : 5 < nthPrime i := by
  calc
    5 = nthPrime 2 := nthPrime_two.symm
    _ < nthPrime i := nthPrime_lt_nthPrime_iff.mpr (by omega)

/-- Every `nthPrime i` with `i ≥ 1` is odd. -/
theorem odd_nthPrime {i : ℕ} (hi : 1 ≤ i) : Odd (nthPrime i) := by
  rcases (prime_nthPrime i).eq_two_or_odd' with h2 | hodd
  · have h3 := three_le_nthPrime hi
    omega
  · exact hodd

/-- The sum of two odd primes `nthPrime i + nthPrime j` (`i, j ≥ 1`) is even. -/
theorem even_nthPrime_add_nthPrime {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Even (nthPrime i + nthPrime j) :=
  (odd_nthPrime hi).add_odd (odd_nthPrime hj)

/-- The sum of three odd primes `nthPrime i + nthPrime j + nthPrime k` (`i, j, k ≥ 1`) is odd. -/
theorem odd_nthPrime_add_add {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    Odd (nthPrime i + nthPrime j + nthPrime k) :=
  ((odd_nthPrime hi).add_odd (odd_nthPrime hj)).add_odd (odd_nthPrime hk)

private def nextPrimeFrom (m : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes m)

private lemma nextPrimeFrom_ge (m : ℕ) : m ≤ nextPrimeFrom m :=
  (Nat.find_spec (Nat.exists_infinite_primes m)).1

private lemma nextPrimeFrom_prime (m : ℕ) : (nextPrimeFrom m).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes m)).2

private lemma nextPrimeFrom_le {m p : ℕ} (hm : m ≤ p) (hp : p.Prime) :
    nextPrimeFrom m ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes m) ⟨hm, hp⟩

private lemma count_nextPrimeFrom {k : ℕ} :
    nextPrimeFrom (if k = 0 then 0 else nthPrime (k - 1) + 1) = nthPrime k := by
  cases k with
  | zero =>
    change nextPrimeFrom 0 = nthPrime 0
    rw [nthPrime_zero]
    exact le_antisymm (nextPrimeFrom_le (Nat.zero_le 2) Nat.prime_two)
      (nextPrimeFrom_prime 0).two_le
  | succ k =>
    change nextPrimeFrom (nthPrime k + 1) = nthPrime (k + 1)
    have hgt : nthPrime k < nthPrime (k + 1) := nthPrime_lt_nthPrime_iff.mpr (Nat.lt_succ_self k)
    have hle : nextPrimeFrom (nthPrime k + 1) ≤ nthPrime (k + 1) :=
      nextPrimeFrom_le hgt (prime_nthPrime (k + 1))
    have hge : nthPrime (k + 1) ≤ nextPrimeFrom (nthPrime k + 1) := by
      have hp := nextPrimeFrom_prime (nthPrime k + 1)
      have hm := nextPrimeFrom_ge (nthPrime k + 1)
      have hcnt : k + 1 ≤ Nat.count Nat.Prime (nextPrimeFrom (nthPrime k + 1)) := by
        have hlt_cnt : k < Nat.count Nat.Prime (nextPrimeFrom (nthPrime k + 1)) := by
          rw [Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime]
          change nthPrime k < nextPrimeFrom (nthPrime k + 1)
          omega
        omega
      rw [nthPrime_def, ← Nat.nth_count hp]
      exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hcnt
    exact le_antisymm hle hge

/-- Prime-list generator starting from lower bound `m` and collecting `count` consecutive primes
in ascending order. -/
noncomputable def generatePrimesFrom : ℕ → ℕ → List ℕ
  | _, 0 => []
  | m, count + 1 =>
    let p := nextPrimeFrom m
    p :: generatePrimesFrom (p + 1) count

/-- List of the first `count` prime numbers in ascending order. -/
noncomputable def generatePrimes (count : ℕ) : List ℕ :=
  generatePrimesFrom 0 count

lemma generatePrimes_def (count : ℕ) :
    generatePrimes count = generatePrimesFrom 0 count := by
  unfold generatePrimes; rfl

private lemma length_generatePrimesFrom (m count : ℕ) :
    (generatePrimesFrom m count).length = count := by
  induction count generalizing m with
  | zero => simp [generatePrimesFrom]
  | succ k ih => simp [generatePrimesFrom, ih]

/-- `generatePrimes count` returns a list of length `count`. -/
@[simp] theorem length_generatePrimes (count : ℕ) : (generatePrimes count).length = count := by
  rw [generatePrimes_def, length_generatePrimesFrom]

private lemma generatePrimesFrom_getElem (k count i : ℕ) (hi : i < count) :
    (generatePrimesFrom (if k = 0 then 0 else nthPrime (k - 1) + 1) count)[i]'(by
      rw [length_generatePrimesFrom]; exact hi) = nthPrime (k + i) := by
  induction count generalizing k i with
  | zero => omega
  | succ count ih =>
    cases i with
    | zero =>
      simp only [generatePrimesFrom, List.getElem_cons_zero, add_zero]
      exact count_nextPrimeFrom
    | succ j =>
      simp only [generatePrimesFrom, List.getElem_cons_succ]
      have hp : nextPrimeFrom (if k = 0 then 0 else nthPrime (k - 1) + 1) = nthPrime k :=
        count_nextPrimeFrom
      have ih' := ih (k + 1) j (Nat.lt_of_succ_lt_succ hi)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at ih'
      convert ih' using 1
      · simp only [hp]
      · ring_nf

/-- Every entry `i < count` of `generatePrimes count` equals `nthPrime i`. -/
@[simp] theorem generatePrimes_getElem (count i : ℕ) (hi : i < count) :
    (generatePrimes count)[i]'(by rw [length_generatePrimes]; exact hi) = nthPrime i := by
  simpa [generatePrimes_def] using generatePrimesFrom_getElem 0 count i hi

/-- The list of the first `2^(l + 1) - 2` primes, matching the edge count of a level-`l` perfect
binary tree. -/
noncomputable def generatePrimesPBT (l : ℕ) : List ℕ :=
  generatePrimes (2 ^ (l + 1) - 2)

lemma generatePrimesPBT_def (l : ℕ) :
    generatePrimesPBT l = generatePrimes (2 ^ (l + 1) - 2) := by
  unfold generatePrimesPBT; rfl

/-- `generatePrimesPBT l` returns a list of length `2^(l + 1) - 2`. -/
@[simp] theorem length_generatePrimesPBT (l : ℕ) :
    (generatePrimesPBT l).length = 2 ^ (l + 1) - 2 := by
  rw [generatePrimesPBT_def, length_generatePrimes]

end Primes

/-! ### 2. Prime Edge Labelings and Prime Antimagic Graphs (§1–§3) -/

section PrimeAntimagic

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An edge labeling `f : G.EdgeLabeling ℕ` is a **prime edge labeling** if every edge label is
prime and distinct edges receive distinct labels. -/
def IsPrimeEdgeLabeling (G : SimpleGraph V) (f : G.EdgeLabeling ℕ) : Prop :=
  (∀ e : G.edgeSet, (f e).Prime) ∧ Function.Injective f

lemma isPrimeEdgeLabeling_def (G : SimpleGraph V) (f : G.EdgeLabeling ℕ) :
    IsPrimeEdgeLabeling G f = ((∀ e : G.edgeSet, (f e).Prime) ∧ Function.Injective f) := by
  unfold IsPrimeEdgeLabeling; rfl

@[simp, grind =]
lemma isPrimeEdgeLabeling_iff {f : G.EdgeLabeling ℕ} :
    IsPrimeEdgeLabeling G f ↔ (∀ e : G.edgeSet, (f e).Prime) ∧ Function.Injective f := by
  rw [isPrimeEdgeLabeling_def]

lemma IsPrimeEdgeLabeling.prime {f : G.EdgeLabeling ℕ} (hf : IsPrimeEdgeLabeling G f)
    (e : G.edgeSet) : (f e).Prime :=
  (isPrimeEdgeLabeling_iff.mp hf).1 e

lemma IsPrimeEdgeLabeling.injective {f : G.EdgeLabeling ℕ} (hf : IsPrimeEdgeLabeling G f) :
    Function.Injective f :=
  (isPrimeEdgeLabeling_iff.mp hf).2

/-- Graph isomorphisms preserve prime edge labelings under pullback. -/
theorem isPrimeEdgeLabeling_pullback_iff (φ : G ≃g H) (f : H.EdgeLabeling ℕ) :
    IsPrimeEdgeLabeling G (f.pullback φ.toHom) ↔ IsPrimeEdgeLabeling H f := by
  rw [isPrimeEdgeLabeling_iff, isPrimeEdgeLabeling_iff]
  have hcomp : ∀ e : H.edgeSet, φ.toHom.mapEdgeSet (φ.symm.toHom.mapEdgeSet e) = e := by
    rintro ⟨e, _⟩; apply Subtype.ext
    induction e using Sym2.ind with | _ a b => simp
  have hinj_map : Function.Injective φ.toHom.mapEdgeSet := by
    rintro ⟨a, _⟩ ⟨b, _⟩ hab
    apply Subtype.ext
    dsimp only
    induction a using Sym2.ind with | _ a₁ a₂ =>
    induction b using Sym2.ind with | _ b₁ b₂ =>
    have hs : Sym2.map φ s(a₁, a₂) = Sym2.map φ s(b₁, b₂) := congrArg Subtype.val hab
    rw [Sym2.map_mk, Sym2.map_mk] at hs
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [φ.injective h1, φ.injective h2]
    · rw [φ.injective h1, φ.injective h2, Sym2.eq_swap]
  refine and_congr ?_ ?_
  · constructor
    · intro h e
      simpa [SimpleGraph.EdgeLabeling.pullback_apply, hcomp e] using h (φ.symm.toHom.mapEdgeSet e)
    · intro h e
      exact h (φ.toHom.mapEdgeSet e)
  · constructor
    · intro h e₁ e₂ heq
      have h' : f.pullback φ.toHom (φ.symm.toHom.mapEdgeSet e₁) =
          f.pullback φ.toHom (φ.symm.toHom.mapEdgeSet e₂) := by
        change f (φ.toHom.mapEdgeSet (φ.symm.toHom.mapEdgeSet e₁)) =
            f (φ.toHom.mapEdgeSet (φ.symm.toHom.mapEdgeSet e₂))
        rw [hcomp e₁, hcomp e₂]
        exact heq
      have hsym := h h'
      simpa [hcomp] using congrArg (φ.toHom.mapEdgeSet) hsym
    · intro h
      exact h.comp hinj_map

/-- An edge labeling `f : G.EdgeLabeling ℕ` is a **prime antimagic labeling** if it assigns
distinct primes to the edges and induces pairwise distinct vertex weights
(`SimpleGraph.inducedWeight f`). -/
def IsPrimeAntimagicLabeling (G : SimpleGraph V) [Finite G.edgeSet]
    (f : G.EdgeLabeling ℕ) : Prop :=
  IsPrimeEdgeLabeling G f ∧ Function.Injective (G.inducedWeight f)

lemma isPrimeAntimagicLabeling_def (G : SimpleGraph V) [Finite G.edgeSet]
    (f : G.EdgeLabeling ℕ) :
    IsPrimeAntimagicLabeling G f =
      (IsPrimeEdgeLabeling G f ∧ Function.Injective (G.inducedWeight f)) := by
  unfold IsPrimeAntimagicLabeling; rfl

@[simp, grind =]
lemma isPrimeAntimagicLabeling_iff [Finite G.edgeSet] {f : G.EdgeLabeling ℕ} :
    IsPrimeAntimagicLabeling G f ↔
      IsPrimeEdgeLabeling G f ∧ Function.Injective (G.inducedWeight f) := by
  rw [isPrimeAntimagicLabeling_def]

lemma IsPrimeAntimagicLabeling.isPrimeEdgeLabeling [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : IsPrimeAntimagicLabeling G f) : IsPrimeEdgeLabeling G f :=
  (isPrimeAntimagicLabeling_iff.mp hf).1

lemma IsPrimeAntimagicLabeling.injective_inducedWeight [Finite G.edgeSet]
    {f : G.EdgeLabeling ℕ} (hf : IsPrimeAntimagicLabeling G f) :
    Function.Injective (G.inducedWeight f) :=
  (isPrimeAntimagicLabeling_iff.mp hf).2

/-- Graph isomorphisms preserve prime antimagic labelings under pullback. -/
theorem isPrimeAntimagicLabeling_pullback_iff [Finite G.edgeSet] [Finite H.edgeSet]
    (φ : G ≃g H) (f : H.EdgeLabeling ℕ) :
    IsPrimeAntimagicLabeling G (f.pullback φ.toHom) ↔ IsPrimeAntimagicLabeling H f := by
  rw [isPrimeAntimagicLabeling_iff, isPrimeAntimagicLabeling_iff]
  refine and_congr (isPrimeEdgeLabeling_pullback_iff φ f) ⟨fun h x y hxy ↦ ?_, fun h _ _ hxy ↦ ?_⟩
  · refine φ.symm.injective (h ?_)
    rw [SimpleGraph.Iso.inducedWeight_pullback, SimpleGraph.Iso.inducedWeight_pullback,
      φ.apply_symm_apply, φ.apply_symm_apply, hxy]
  · rw [SimpleGraph.Iso.inducedWeight_pullback, SimpleGraph.Iso.inducedWeight_pullback] at hxy
    exact φ.injective (h hxy)

/-- An edge labeling `f : G.EdgeLabeling ℕ` uses the **first `|E(G)|` consecutive primes** if it
bijects `G.edgeSet` onto `{2, 3, 5, ..., p_{|E(G)|}}`. -/
def IsConsecutivePrimeEdgeLabeling (G : SimpleGraph V) (f : G.EdgeLabeling ℕ) : Prop :=
  Set.BijOn f Set.univ (nthPrime '' Set.Iio G.edgeSet.ncard)

lemma isConsecutivePrimeEdgeLabeling_def (G : SimpleGraph V) (f : G.EdgeLabeling ℕ) :
    IsConsecutivePrimeEdgeLabeling G f =
      Set.BijOn f Set.univ (nthPrime '' Set.Iio G.edgeSet.ncard) := by
  unfold IsConsecutivePrimeEdgeLabeling; rfl

@[simp, grind =]
lemma isConsecutivePrimeEdgeLabeling_iff {f : G.EdgeLabeling ℕ} :
    IsConsecutivePrimeEdgeLabeling G f ↔
      Set.BijOn f Set.univ (nthPrime '' Set.Iio G.edgeSet.ncard) := by
  rw [isConsecutivePrimeEdgeLabeling_def]

/-- Every consecutive-prime edge labeling is a prime edge labeling. -/
theorem IsConsecutivePrimeEdgeLabeling.isPrimeEdgeLabeling
    {f : G.EdgeLabeling ℕ} (hf : IsConsecutivePrimeEdgeLabeling G f) :
    IsPrimeEdgeLabeling G f := by
  rw [isConsecutivePrimeEdgeLabeling_iff] at hf
  refine isPrimeEdgeLabeling_iff.mpr ⟨fun e ↦ ?_, Set.injOn_univ.mp hf.injOn⟩
  obtain ⟨i, -, hi⟩ := hf.mapsTo (Set.mem_univ e)
  exact hi ▸ prime_nthPrime i

/-- Any bijection `σ : G.edgeSet ≃ Fin G.edgeSet.ncard` yields a consecutive-prime edge labeling
`e ↦ nthPrime (σ e).val`. -/
theorem isConsecutivePrimeEdgeLabeling_of_equiv
    (σ : G.edgeSet ≃ Fin G.edgeSet.ncard) :
    IsConsecutivePrimeEdgeLabeling G (fun e ↦ nthPrime (σ e).val : G.EdgeLabeling ℕ) := by
  let f : G.EdgeLabeling ℕ := fun e ↦ nthPrime (σ e).val
  change IsConsecutivePrimeEdgeLabeling G f
  rw [isConsecutivePrimeEdgeLabeling_iff]
  refine ⟨fun e _ ↦ ⟨(σ e).val, (σ e).isLt, rfl⟩,
    fun e₁ _ e₂ _ h ↦ σ.injective (Fin.ext (nthPrime_injective h)),
    fun y hy ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := hy
  refine ⟨σ.symm ⟨i, hi⟩, Set.mem_univ _, ?_⟩
  simp [f]

/-- A **consecutive-prime antimagic labeling** bijects `G.edgeSet` onto the first `|E(G)|` primes
and induces pairwise distinct vertex weights. -/
def IsConsecutivePrimeAntimagicLabeling (G : SimpleGraph V) [Finite G.edgeSet]
    (f : G.EdgeLabeling ℕ) : Prop :=
  IsConsecutivePrimeEdgeLabeling G f ∧ Function.Injective (G.inducedWeight f)

lemma isConsecutivePrimeAntimagicLabeling_def (G : SimpleGraph V) [Finite G.edgeSet]
    (f : G.EdgeLabeling ℕ) :
    IsConsecutivePrimeAntimagicLabeling G f =
      (IsConsecutivePrimeEdgeLabeling G f ∧ Function.Injective (G.inducedWeight f)) := by
  unfold IsConsecutivePrimeAntimagicLabeling; rfl

@[simp, grind =]
lemma isConsecutivePrimeAntimagicLabeling_iff [Finite G.edgeSet] {f : G.EdgeLabeling ℕ} :
    IsConsecutivePrimeAntimagicLabeling G f ↔
      IsConsecutivePrimeEdgeLabeling G f ∧ Function.Injective (G.inducedWeight f) := by
  rw [isConsecutivePrimeAntimagicLabeling_def]

/-- Every consecutive-prime antimagic labeling is a prime antimagic labeling. -/
theorem IsConsecutivePrimeAntimagicLabeling.isPrimeAntimagicLabeling [Finite G.edgeSet]
    {f : G.EdgeLabeling ℕ} (hf : IsConsecutivePrimeAntimagicLabeling G f) :
    IsPrimeAntimagicLabeling G f :=
  isPrimeAntimagicLabeling_iff.mpr
    ⟨(isConsecutivePrimeAntimagicLabeling_iff.mp hf).1.isPrimeEdgeLabeling,
     (isConsecutivePrimeAntimagicLabeling_iff.mp hf).2⟩

/-- Graph isomorphisms preserve consecutive-prime edge labelings under pullback. -/
theorem isConsecutivePrimeEdgeLabeling_pullback_iff
    (φ : G ≃g H) (f : H.EdgeLabeling ℕ) :
    IsConsecutivePrimeEdgeLabeling G (f.pullback φ.toHom) ↔
      IsConsecutivePrimeEdgeLabeling H f := by
  have hncard : G.edgeSet.ncard = H.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr φ.mapEdgeSet
  rw [isConsecutivePrimeEdgeLabeling_iff, isConsecutivePrimeEdgeLabeling_iff, hncard]
  have hbij : Set.BijOn φ.mapEdgeSet Set.univ Set.univ := φ.mapEdgeSet.bijective.bijOn_univ
  have hcomp : (f.pullback φ.toHom : G.edgeSet → ℕ) = f ∘ φ.mapEdgeSet := rfl
  rw [hcomp]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp hbij⟩
  have h' := h.comp φ.mapEdgeSet.symm.bijective.bijOn_univ
  rwa [show (f ∘ φ.mapEdgeSet) ∘ φ.mapEdgeSet.symm = f from
    funext fun e ↦ congrArg f (φ.mapEdgeSet.apply_symm_apply e)] at h'

/-- Graph isomorphisms preserve consecutive-prime antimagic labelings under pullback. -/
theorem isConsecutivePrimeAntimagicLabeling_pullback_iff [Finite G.edgeSet]
    [Finite H.edgeSet] (φ : G ≃g H) (f : H.EdgeLabeling ℕ) :
    IsConsecutivePrimeAntimagicLabeling G (f.pullback φ.toHom) ↔
      IsConsecutivePrimeAntimagicLabeling H f := by
  rw [isConsecutivePrimeAntimagicLabeling_iff, isConsecutivePrimeAntimagicLabeling_iff]
  refine and_congr (isConsecutivePrimeEdgeLabeling_pullback_iff φ f)
    ⟨fun h x y hxy ↦ ?_, fun h _ _ hxy ↦ ?_⟩
  · refine φ.symm.injective (h ?_)
    rw [SimpleGraph.Iso.inducedWeight_pullback, SimpleGraph.Iso.inducedWeight_pullback,
      φ.apply_symm_apply, φ.apply_symm_apply, hxy]
  · rw [SimpleGraph.Iso.inducedWeight_pullback, SimpleGraph.Iso.inducedWeight_pullback] at hxy
    exact φ.injective (h hxy)

/-- A finite-edge graph `G` is **prime antimagic** if it admits a prime antimagic labeling. -/
def IsPrimeAntimagic (G : SimpleGraph V) [Finite G.edgeSet] : Prop :=
  ∃ f : G.EdgeLabeling ℕ, IsPrimeAntimagicLabeling G f

lemma isPrimeAntimagic_def (G : SimpleGraph V) [Finite G.edgeSet] :
    IsPrimeAntimagic G = ∃ f : G.EdgeLabeling ℕ, IsPrimeAntimagicLabeling G f := by
  unfold IsPrimeAntimagic; rfl

@[simp, grind =]
lemma isPrimeAntimagic_iff [Finite G.edgeSet] :
    IsPrimeAntimagic G ↔ ∃ f : G.EdgeLabeling ℕ, IsPrimeAntimagicLabeling G f := by
  rw [isPrimeAntimagic_def]

/-- A finite-edge graph `G` is **consecutive-prime antimagic** if it admits a consecutive-prime
antimagic labeling using `{2, 3, ..., p_{|E(G)|}}`. -/
def IsConsecutivePrimeAntimagic (G : SimpleGraph V) [Finite G.edgeSet] : Prop :=
  ∃ f : G.EdgeLabeling ℕ, IsConsecutivePrimeAntimagicLabeling G f

lemma isConsecutivePrimeAntimagic_def (G : SimpleGraph V) [Finite G.edgeSet] :
    IsConsecutivePrimeAntimagic G =
      ∃ f : G.EdgeLabeling ℕ, IsConsecutivePrimeAntimagicLabeling G f := by
  unfold IsConsecutivePrimeAntimagic; rfl

@[simp, grind =]
lemma isConsecutivePrimeAntimagic_iff [Finite G.edgeSet] :
    IsConsecutivePrimeAntimagic G ↔
      ∃ f : G.EdgeLabeling ℕ, IsConsecutivePrimeAntimagicLabeling G f := by
  rw [isConsecutivePrimeAntimagic_def]

/-- Every consecutive-prime antimagic graph is prime antimagic. -/
theorem IsConsecutivePrimeAntimagic.isPrimeAntimagic [Finite G.edgeSet]
    (h : IsConsecutivePrimeAntimagic G) : IsPrimeAntimagic G := by
  obtain ⟨f, hf⟩ := isConsecutivePrimeAntimagic_iff.mp h
  exact isPrimeAntimagic_iff.mpr ⟨f, hf.isPrimeAntimagicLabeling⟩

/-- Graph isomorphisms preserve `IsPrimeAntimagic`. -/
theorem isPrimeAntimagic_iso_iff [Finite G.edgeSet] [Finite H.edgeSet] (φ : G ≃g H) :
    IsPrimeAntimagic G ↔ IsPrimeAntimagic H := by
  rw [isPrimeAntimagic_iff, isPrimeAntimagic_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f.pullback φ.symm.toHom,
      (isPrimeAntimagicLabeling_pullback_iff φ.symm f).mpr hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.pullback φ.toHom,
      (isPrimeAntimagicLabeling_pullback_iff φ f).mpr hf⟩⟩

/-- Graph isomorphisms preserve `IsConsecutivePrimeAntimagic`. -/
theorem isConsecutivePrimeAntimagic_iso_iff [Finite G.edgeSet] [Finite H.edgeSet]
    (φ : G ≃g H) : IsConsecutivePrimeAntimagic G ↔ IsConsecutivePrimeAntimagic H := by
  rw [isConsecutivePrimeAntimagic_iff, isConsecutivePrimeAntimagic_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f.pullback φ.symm.toHom,
      (isConsecutivePrimeAntimagicLabeling_pullback_iff φ.symm f).mpr hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.pullback φ.toHom,
      (isConsecutivePrimeAntimagicLabeling_pullback_iff φ f).mpr hf⟩⟩

/-- Every simple graph on a subsingleton vertex type (`|V| ≤ 1`) is vacuously
consecutive-prime antimagic (and hence prime antimagic), with zero edges. -/
theorem isConsecutivePrimeAntimagic_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    [Finite G.edgeSet] : IsConsecutivePrimeAntimagic G := by
  have hempty : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ u v => exact G.ne_of_adj (G.mem_edgeSet.mp he) (Subsingleton.elim u v)⟩
  have hncard : G.edgeSet.ncard = 0 := by
    rw [← Nat.card_coe_set_eq]; exact Nat.card_of_isEmpty
  rw [isConsecutivePrimeAntimagic_iff]
  let f : G.EdgeLabeling ℕ := fun _ ↦ 0
  refine ⟨f, isConsecutivePrimeAntimagicLabeling_iff.mpr ⟨?_, fun u v _ ↦
    Subsingleton.elim u v⟩⟩
  have himg : nthPrime '' Set.Iio 0 = ∅ := by ext x; simp
  rw [isConsecutivePrimeEdgeLabeling_iff, hncard, himg]
  exact ⟨fun e _ ↦ False.elim (hempty.false e), fun e _ ↦ False.elim (hempty.false e),
    fun _ hx ↦ False.elim hx⟩

/-- Every simple graph on a subsingleton vertex type is vacuously prime antimagic. -/
theorem isPrimeAntimagic_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    [Finite G.edgeSet] : IsPrimeAntimagic G :=
  (isConsecutivePrimeAntimagic_of_subsingleton G).isPrimeAntimagic

/-- The complete graph `K₂` (`SimpleGraph.completeGraph (Fin 2)`) admits no prime antimagic
labeling, since its two vertices share the unique edge and thus have equal induced weight. -/
theorem not_isPrimeAntimagic_completeGraph_fin_two :
    ¬ IsPrimeAntimagic (SimpleGraph.completeGraph (Fin 2)) := by
  intro h
  obtain ⟨f, hf⟩ := isPrimeAntimagic_iff.mp h
  have hinj := hf.injective_inducedWeight
  have h01 : (SimpleGraph.completeGraph (Fin 2)).Adj 0 1 := by decide
  have hl0 : (SimpleGraph.completeGraph (Fin 2)).IsLeaf 0 :=
    ⟨1, h01, fun w hw ↦ by fin_cases w <;> simp_all⟩
  have hl1 : (SimpleGraph.completeGraph (Fin 2)).IsLeaf 1 :=
    ⟨0, h01.symm, fun w hw ↦ by fin_cases w <;> simp_all⟩
  have heq : (SimpleGraph.completeGraph (Fin 2)).inducedWeight f 0 =
      (SimpleGraph.completeGraph (Fin 2)).inducedWeight f 1 := by
    rw [SimpleGraph.inducedWeight_of_isLeaf f hl0 h01,
      SimpleGraph.inducedWeight_of_isLeaf f hl1 h01.symm]
    exact congrArg f (Subtype.ext Sym2.eq_swap)
  exact absurd (hinj heq) (by decide)

end PrimeAntimagic

/-! ### 3. Conjecture 1 (`template.tex:109–111`) and Small Witnesses -/

section ConjectureOne

/-- Connected form of the prime-antimagic graph conjecture: every finite connected simple graph
on at least `3` vertices admits a prime antimagic edge labeling. -/
def PrimeAntimagicConjectureConnected : Prop :=
  ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
    G.Connected → 3 ≤ Nat.card V → IsPrimeAntimagic G

lemma primeAntimagicConjectureConnected_def :
    PrimeAntimagicConjectureConnected =
      (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        G.Connected → 3 ≤ Nat.card V → IsPrimeAntimagic G) := by
  unfold PrimeAntimagicConjectureConnected; rfl

/-- Stronger consecutive-prime connected form of the prime-antimagic graph conjecture: every
finite connected simple graph on at least `3` vertices is consecutive-prime antimagic. -/
def ConsecutivePrimeAntimagicConjectureConnected : Prop :=
  ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
    G.Connected → 3 ≤ Nat.card V → IsConsecutivePrimeAntimagic G

lemma consecutivePrimeAntimagicConjectureConnected_def :
    ConsecutivePrimeAntimagicConjectureConnected =
      (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        G.Connected → 3 ≤ Nat.card V → IsConsecutivePrimeAntimagic G) := by
  unfold ConsecutivePrimeAntimagicConjectureConnected; rfl

/-- Literal prime-antimagic graph conjecture omitting connectedness: every finite simple graph on
at least `3` vertices is prime antimagic. -/
def PrimeAntimagicConjectureLiteral : Prop :=
  ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
    3 ≤ Nat.card V → IsPrimeAntimagic G

lemma primeAntimagicConjectureLiteral_def :
    PrimeAntimagicConjectureLiteral =
      (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        3 ≤ Nat.card V → IsPrimeAntimagic G) := by
  unfold PrimeAntimagicConjectureLiteral; rfl

private instance instFiniteEdgeSetBotFin3 : Finite (⊥ : SimpleGraph (Fin 3)).edgeSet := by
  have : IsEmpty (⊥ : SimpleGraph (Fin 3)).edgeSet := ⟨fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ u v => exact he⟩
  exact inferInstance

private instance instFiniteEdgeSetK2SumUnit :
    Finite ((SimpleGraph.completeGraph (Fin 2)) ⊕g (⊥ : SimpleGraph Unit)).edgeSet := by
  have hbot : IsEmpty (⊥ : SimpleGraph Unit).edgeSet := ⟨fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v => exact he⟩
  exact Finite.of_equiv _ SimpleGraph.edgeSetSumEquiv.symm

/-- The `3`-vertex edgeless graph `⊥ : SimpleGraph (Fin 3)` is not prime antimagic, since every
vertex has induced weight `0`. -/
theorem not_isPrimeAntimagic_bot_fin_three :
    ¬ IsPrimeAntimagic (⊥ : SimpleGraph (Fin 3)) := by
  intro h
  obtain ⟨f, hf⟩ := isPrimeAntimagic_iff.mp h
  have hinj := hf.injective_inducedWeight
  have h0 : (⊥ : SimpleGraph (Fin 3)).inducedWeight f 0 = 0 :=
    SimpleGraph.inducedWeight_eq_zero_of_forall_not_adj f fun _ h' ↦ h'
  have h1 : (⊥ : SimpleGraph (Fin 3)).inducedWeight f 1 = 0 :=
    SimpleGraph.inducedWeight_eq_zero_of_forall_not_adj f fun _ h' ↦ h'
  exact absurd (hinj (h0.trans h1.symm)) (by decide)

/-- The `3`-vertex disconnected graph `K₂ ⊕ K₁` is not prime antimagic, since the two vertices of
`K₂` share a single incident edge and hence have equal induced weights. -/
theorem not_isPrimeAntimagic_k2_disjoint_k1 :
    ¬ IsPrimeAntimagic ((SimpleGraph.completeGraph (Fin 2)) ⊕g (⊥ : SimpleGraph Unit)) := by
  classical
  let G := (SimpleGraph.completeGraph (Fin 2)) ⊕g (⊥ : SimpleGraph Unit)
  intro h
  obtain ⟨f, hf⟩ := isPrimeAntimagic_iff.mp h
  have hinj := hf.injective_inducedWeight
  have h01 : G.Adj (.inl 0) (.inl 1) := by simp [G]
  have hl0 : G.IsLeaf (.inl 0) := ⟨.inl 1, h01, fun w hw ↦ by
    rcases w with i | u
    · simp only [G, SimpleGraph.sum_adj_inl, SimpleGraph.top_adj, ne_eq] at hw
      fin_cases i
      · exact absurd rfl hw
      · rfl
    · simp [G] at hw⟩
  have hl1 : G.IsLeaf (.inl 1) := ⟨.inl 0, h01.symm, fun w hw ↦ by
    rcases w with i | u
    · simp only [G, SimpleGraph.sum_adj_inl, SimpleGraph.top_adj, ne_eq] at hw
      fin_cases i
      · rfl
      · exact absurd rfl hw
    · simp [G] at hw⟩
  have heq : G.inducedWeight f (.inl 0) = G.inducedWeight f (.inl 1) := by
    rw [SimpleGraph.inducedWeight_of_isLeaf f hl0 h01,
      SimpleGraph.inducedWeight_of_isLeaf f hl1 h01.symm]
    exact congrArg f (Subtype.ext Sym2.eq_swap)
  exact absurd (hinj heq) (by decide)

/-- The literal prime-antimagic conjecture without connectedness is false, refuted by `K₂ ⊕ K₁`
(and by `⊥ : SimpleGraph (Fin 3)`). -/
theorem not_primeAntimagicConjectureLiteral : ¬ PrimeAntimagicConjectureLiteral := by
  intro h
  rw [primeAntimagicConjectureLiteral_def] at h
  exact not_isPrimeAntimagic_k2_disjoint_k1
    (h ((SimpleGraph.completeGraph (Fin 2)) ⊕g (⊥ : SimpleGraph Unit)) (by simp))

/-- Non-vacuity and positive small-graph witness: the connected `3`-vertex path `P₃` satisfies the
hypotheses of `PrimeAntimagicConjectureConnected` and is consecutive-prime antimagic (edge labels
`2, 3`, vertex weights `2, 5, 3`). -/
theorem isConsecutivePrimeAntimagic_pathGraph_three :
    (SimpleGraph.pathGraph 3).Connected ∧
      3 ≤ Nat.card (Fin 3) ∧
      IsConsecutivePrimeAntimagic (SimpleGraph.pathGraph 3) := by
  classical
  refine ⟨SimpleGraph.connected_pathGraph.mpr (by decide), by simp, ?_⟩
  let G := SimpleGraph.pathGraph 3
  have e01 : G.Adj 0 1 := by decide
  have e12 : G.Adj 1 2 := by decide
  let edge01 : G.edgeSet := ⟨s(0, 1), G.mem_edgeSet.mpr e01⟩
  let edge12 : G.edgeSet := ⟨s(1, 2), G.mem_edgeSet.mpr e12⟩
  have hne_e : edge01 ≠ edge12 := by
    intro h
    have hs : (s(0, 1) : Sym2 (Fin 3)) = s(1, 2) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  have hset : (Finset.univ : Finset G.edgeSet) = {edge01, edge12} := by
    ext ⟨e, he⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      fin_cases u <;> fin_cases v <;>
        first
        | exact absurd huv (by dsimp only; decide)
        | (left; apply Subtype.ext; dsimp only; first | rfl | exact Sym2.eq_swap)
        | (right; apply Subtype.ext; dsimp only; first | rfl | exact Sym2.eq_swap)
  have hcard : G.edgeSet.ncard = 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Finset.card_univ, hset,
      Finset.card_pair hne_e]
  let f : G.EdgeLabeling ℕ := fun e ↦ if e = edge01 then 2 else 3
  have hf01 : f edge01 = 2 := by simp [f]
  have hf12 : f edge12 = 3 := by simp [f, hne_e.symm]
  have h01' : G.Adj 1 0 := e01.symm
  have h21' : G.Adj 2 1 := e12.symm
  have hl0 : G.IsLeaf 0 := ⟨1, e01, fun w hw ↦ by
    fin_cases w <;> simp_all [G, SimpleGraph.pathGraph_adj]⟩
  have hl2 : G.IsLeaf 2 := ⟨1, h21', fun w hw ↦ by
    fin_cases w <;> simp_all [G, SimpleGraph.pathGraph_adj]⟩
  have hw0 : G.inducedWeight f 0 = 2 := by
    rw [SimpleGraph.inducedWeight_of_isLeaf f hl0 e01]
    exact hf01
  have hw2 : G.inducedWeight f 2 = 3 := by
    rw [SimpleGraph.inducedWeight_of_isLeaf f hl2 h21']
    have heq : (⟨s(2, 1), G.mem_edgeSet.mpr h21'⟩ : G.edgeSet) = edge12 :=
      Subtype.ext Sym2.eq_swap
    change f ⟨s(2, 1), _⟩ = 3
    rw [heq, hf12]
  have hw1 : G.inducedWeight f 1 = 5 := by
    rw [SimpleGraph.inducedWeight_eq_sum_neighborFinset]
    have hnf : G.neighborFinset 1 = {0, 2} := by
      ext v; fin_cases v <;> simp [G, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
    have hatt : (G.neighborFinset 1).attach =
        {⟨0, by simp [hnf]⟩, ⟨2, by simp [hnf]⟩} := by
      ext ⟨w, hw⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      simp only [hnf, Finset.mem_insert, Finset.mem_singleton] at hw
      exact hw
    have hne02 : (⟨0, by simp [hnf]⟩ : G.neighborFinset 1) ≠ ⟨2, by simp [hnf]⟩ := by
      intro h; simp at h
    change ∑ w ∈ (G.neighborFinset 1).attach,
        f ⟨s(1, w.1), G.mem_edgeSet.mpr ((SimpleGraph.mem_neighborFinset G 1 w.1).mp w.2)⟩ = 5
    rw [hatt, Finset.sum_pair hne02]
    have heq0 : (⟨s(1, 0), G.mem_edgeSet.mpr ((SimpleGraph.mem_neighborFinset G 1 0).mp
        (by simp [hnf]))⟩ : G.edgeSet) = edge01 := Subtype.ext Sym2.eq_swap
    have heq2 : (⟨s(1, 2), G.mem_edgeSet.mpr ((SimpleGraph.mem_neighborFinset G 1 2).mp
        (by simp [hnf]))⟩ : G.edgeSet) = edge12 := rfl
    rw [heq0, heq2, hf01, hf12]
  rw [isConsecutivePrimeAntimagic_iff]
  refine ⟨f, isConsecutivePrimeAntimagicLabeling_iff.mpr ⟨?_, fun u v huv ↦ ?_⟩⟩
  · rw [isConsecutivePrimeEdgeLabeling_iff, hcard]
    refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ heq ↦ ?_, fun y hy ↦ ?_⟩
    · by_cases h1 : e = edge01
      · rw [h1, hf01]; exact ⟨0, by decide, nthPrime_zero⟩
      · have h2 : e = edge12 := by
          have hm : e ∈ ({edge01, edge12} : Finset G.edgeSet) := hset ▸ Finset.mem_univ e
          simpa [h1] using hm
        rw [h2, hf12]; exact ⟨1, by decide, nthPrime_one⟩
    · have hm₁ : e₁ ∈ ({edge01, edge12} : Finset G.edgeSet) := hset ▸ Finset.mem_univ e₁
      have hm₂ : e₂ ∈ ({edge01, edge12} : Finset G.edgeSet) := hset ▸ Finset.mem_univ e₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
      rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
      · rfl
      · rw [hf01, hf12] at heq; omega
      · rw [hf12, hf01] at heq; omega
      · rfl
    · obtain ⟨i, hi, rfl⟩ := hy
      have hi2 : i < 2 := hi
      interval_cases i
      · exact ⟨edge01, Set.mem_univ _, by rw [hf01, nthPrime_zero]⟩
      · exact ⟨edge12, Set.mem_univ _, by rw [hf12, nthPrime_one]⟩
  · have hw : ∀ w : Fin 3, G.inducedWeight f w = ![2, 5, 3] w := fun w ↦ by
      fin_cases w <;> first | exact hw0 | exact hw1 | exact hw2
    rw [hw u, hw v] at huv
    fin_cases u <;> fin_cases v <;> simp at huv ⊢

/-- Positive small-graph witness: the complete graph `K₃` is consecutive-prime antimagic (edge
labels `2, 3, 5`, vertex weights `5, 7, 8`). -/
theorem isConsecutivePrimeAntimagic_completeGraph_three :
    IsConsecutivePrimeAntimagic (SimpleGraph.completeGraph (Fin 3)) := by
  classical
  let G := SimpleGraph.completeGraph (Fin 3)
  have e01 : G.Adj 0 1 := by decide
  have e02 : G.Adj 0 2 := by decide
  have e12 : G.Adj 1 2 := by decide
  let edge01 : G.edgeSet := ⟨s(0, 1), G.mem_edgeSet.mpr e01⟩
  let edge02 : G.edgeSet := ⟨s(0, 2), G.mem_edgeSet.mpr e02⟩
  let edge12 : G.edgeSet := ⟨s(1, 2), G.mem_edgeSet.mpr e12⟩
  have h01_02 : edge01 ≠ edge02 := fun h ↦ by
    have hs := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
  have h01_12 : edge01 ≠ edge12 := fun h ↦ by
    have hs := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  have h02_12 : edge02 ≠ edge12 := fun h ↦ by
    have hs := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  have hset : (Finset.univ : Finset G.edgeSet) = {edge01, edge02, edge12} := by
    ext ⟨e, he⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      fin_cases u <;> fin_cases v <;>
        first
        | exact absurd huv (by dsimp only; decide)
        | (left; apply Subtype.ext; dsimp only; first | rfl | exact Sym2.eq_swap)
        | (right; left; apply Subtype.ext; dsimp only; first | rfl | exact Sym2.eq_swap)
        | (right; right; apply Subtype.ext; dsimp only; first | rfl | exact Sym2.eq_swap)
  have hcard : G.edgeSet.ncard = 3 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Finset.card_univ, hset,
      Finset.card_insert_of_notMem (by simp [h01_02, h01_12]), Finset.card_pair h02_12]
  let f : G.EdgeLabeling ℕ := fun e ↦ if e = edge01 then 2 else if e = edge02 then 3 else 5
  have hf01 : f edge01 = 2 := by simp [f]
  have hf02 : f edge02 = 3 := by simp [f, h01_02.symm]
  have hf12 : f edge12 = 5 := by simp [f, h01_12.symm, h02_12.symm]
  have hsum_pair : ∀ (v a b : Fin 3) (ha : v ≠ a) (hb : v ≠ b) (hab : a ≠ b)
      (hnf : G.neighborFinset v = {a, b}),
      G.inducedWeight f v =
        f ⟨s(v, a), G.mem_edgeSet.mpr ha⟩ + f ⟨s(v, b), G.mem_edgeSet.mpr hb⟩ := by
    intro v a b ha hb hab hnf
    rw [SimpleGraph.inducedWeight_eq_sum_neighborFinset]
    have hatt : (G.neighborFinset v).attach =
        {⟨a, by simp [hnf]⟩, ⟨b, by simp [hnf]⟩} := by
      ext ⟨w, hw⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      simp only [hnf, Finset.mem_insert, Finset.mem_singleton] at hw
      exact hw
    have hne' : (⟨a, by simp [hnf]⟩ : G.neighborFinset v) ≠ ⟨b, by simp [hnf]⟩ :=
      ne_of_apply_ne Subtype.val hab
    change ∑ w ∈ (G.neighborFinset v).attach,
        f ⟨s(v, w.1), G.mem_edgeSet.mpr ((SimpleGraph.mem_neighborFinset G v w.1).mp w.2)⟩ = _
    rw [hatt, Finset.sum_pair hne']
  have hw0 : G.inducedWeight f 0 = 5 := by
    rw [hsum_pair 0 1 2 (by decide) (by decide) (by decide) (by
      ext v; fin_cases v <;> simp [G])]
    change f edge01 + f edge02 = 5
    rw [hf01, hf02]
  have hw1 : G.inducedWeight f 1 = 7 := by
    rw [hsum_pair 1 0 2 (by decide) (by decide) (by decide) (by
      ext v; fin_cases v <;> simp [G])]
    have heq0 : (⟨s(1, 0), G.mem_edgeSet.mpr (by decide)⟩ : G.edgeSet) = edge01 :=
      Subtype.ext Sym2.eq_swap
    change f ⟨s(1, 0), _⟩ + f edge12 = 7
    rw [heq0, hf01, hf12]
  have hw2 : G.inducedWeight f 2 = 8 := by
    rw [hsum_pair 2 0 1 (by decide) (by decide) (by decide) (by
      ext v; fin_cases v <;> simp [G])]
    have heq0 : (⟨s(2, 0), G.mem_edgeSet.mpr (by decide)⟩ : G.edgeSet) = edge02 :=
      Subtype.ext Sym2.eq_swap
    have heq1 : (⟨s(2, 1), G.mem_edgeSet.mpr (by decide)⟩ : G.edgeSet) = edge12 :=
      Subtype.ext Sym2.eq_swap
    rw [heq0, heq1, hf02, hf12]
  rw [isConsecutivePrimeAntimagic_iff]
  refine ⟨f, isConsecutivePrimeAntimagicLabeling_iff.mpr ⟨?_, fun u v huv ↦ ?_⟩⟩
  · rw [isConsecutivePrimeEdgeLabeling_iff, hcard]
    refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ heq ↦ ?_, fun y hy ↦ ?_⟩
    · have hm : e ∈ ({edge01, edge02, edge12} : Finset G.edgeSet) := hset ▸ Finset.mem_univ e
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · rw [hf01]; exact ⟨0, by decide, nthPrime_zero⟩
      · rcases Finset.mem_insert.mp hm' with rfl | hm''
        · rw [hf02]; exact ⟨1, by decide, nthPrime_one⟩
        · rw [Finset.mem_singleton.mp hm'', hf12]; exact ⟨2, by decide, nthPrime_two⟩
    · have hm₁ : e₁ ∈ ({edge01, edge02, edge12} : Finset G.edgeSet) := hset ▸ Finset.mem_univ e₁
      have hm₂ : e₂ ∈ ({edge01, edge02, edge12} : Finset G.edgeSet) := hset ▸ Finset.mem_univ e₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
      rcases hm₁ with rfl | rfl | rfl <;> rcases hm₂ with rfl | rfl | rfl
      all_goals
        first
        | rfl
        | (rw [hf01, hf02] at heq; omega)
        | (rw [hf01, hf12] at heq; omega)
        | (rw [hf02, hf12] at heq; omega)
    · obtain ⟨i, hi, rfl⟩ := hy
      have hi3 : i < 3 := hi
      interval_cases i
      · exact ⟨edge01, Set.mem_univ _, by rw [hf01, nthPrime_zero]⟩
      · exact ⟨edge02, Set.mem_univ _, by rw [hf02, nthPrime_one]⟩
      · exact ⟨edge12, Set.mem_univ _, by rw [hf12, nthPrime_two]⟩
  · have hw : ∀ w : Fin 3, G.inducedWeight f w = ![5, 7, 8] w := fun w ↦ by
      fin_cases w <;> first | exact hw0 | exact hw1 | exact hw2
    rw [hw u, hw v] at huv
    fin_cases u <;> fin_cases v <;> simp at huv ⊢

end ConjectureOne

end Papers.arxiv_2403_17969
