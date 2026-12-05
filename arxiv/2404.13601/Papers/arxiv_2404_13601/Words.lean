module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -P. Allouche, J. -Y. Yao, "Opacity
   complexity of automatic sequences. The general case", arXiv:2404.13601 (v1),
   https://arxiv.org/abs/2404.13601. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Words and the Prefix Ultrametric (`arXiv:2404.13601`)

Finite and infinite words $\widehat{A} = A^* \cup A^{\mathbb{N}}$, concatenation, finite prefixes,
and the prefix ultrametric $\mathbf{d}_A$ under standard Lean axioms for J. -P. Allouche and
J. -Y. Yao, *Opacity complexity of automatic sequences. The general case* (`arXiv:2404.13601v1`,
Section 1).

## Main declarations

- `Papers.arxiv_2404_13601.Word`, `Word.length`, `Word.get?`, `Word.append`, `Word.take`,
  `Word.slicePrefix`: the space $\widehat{A} = A^* \cup A^{\mathbb{N}}$ of finite and infinite
  words over `A`, length in `ℕ∞`, concatenation $w * v$, and finite prefixes $w[0, n]$.
- `Papers.arxiv_2404_13601.Word.firstDiff`, `Word.prefixDist`, `Word.instMetricSpaceWord`,
  `Word.instIsUltrametricDistWord`: the prefix ultrametric $\mathbf{d}_A$ on $\widehat{A}$.
- `Papers.arxiv_2404_13601.Word.denseRange_fin`, `Word.completeSpace`, `Word.compactSpace`,
  `Word.isCompact_range_inf`: completeness of $\widehat{A}$, density of $A^*$ in $\widehat{A}$,
  compactness of $\widehat{A}$ when `A` is finite, and compactness of the subspace $A^{\mathbb{N}}$.
- `Papers.arxiv_2404_13601.infPrefixDist`: restriction of $\mathbf{d}_A$ to infinite words
  $A^{\mathbb{N}}$.

## Source correspondence

- Section 1 (pp. 1–2, lines 83–130): `Word`, `Word.length`, `Word.append`, `Word.slicePrefix`,
  `Word.prefixDist`, `Word.instMetricSpaceWord`, `Word.denseRange_fin`, `Word.compactSpace`,
  `Word.isCompact_range_inf`, `infPrefixDist`.

## Formalization Notes

- Section 1 (p. 2, lines 124–127): when $w \neq v$ and one word is a proper prefix of the other,
  the literal index set $\{n : w(n) \neq v(n),\ 0 \le n < \min(|w|, |v|)\}$ is empty; comparing
  `Option A`-valued positions `Word.get? n` assigns first disagreement $\min(|w|, |v|)$ and
  distance $2^{-\min(|w|, |v|)}$, making $(\widehat{A}, \mathbf{d}_A)$ a compact ultrametric space
  containing $A^*$ as a dense subset. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_13601

/-- Elements of $\widehat{A} = A^* \cup A^{\mathbb{N}}$, either a finite word `Word.fin w` or an
infinite word `Word.inf f` over an alphabet `A`. -/
inductive Word (A : Type*) : Type _
  | fin : List A → Word A
  | inf : (ℕ → A) → Word A

namespace Word

variable {A : Type*}

/-- The length $|w| \in \mathbb{N} \cup \{+\infty\}$ of a word `w : Word A`. -/
def length : Word A → ℕ∞
  | fin w => w.length
  | inf _ => ⊤

/-- Unfolded definition of `Word.length`. -/
theorem length_def (w : Word A) :
    w.length = match w with | fin l => (l.length : ℕ∞) | inf _ => ⊤ := by
  cases w <;> rfl

@[simp, grind =]
theorem length_fin (w : List A) : (fin w).length = w.length := by rfl

@[simp, grind =]
theorem length_inf (f : ℕ → A) : (inf f).length = ⊤ := by rfl

/-- The empty finite word has length `0`. -/
theorem length_fin_nil : (fin ([] : List A)).length = 0 := by rfl

/-- The `n`-th letter of `w : Word A`, returning `none` when `n` is at least `w.length`. -/
def get? : Word A → ℕ → Option A
  | fin w, n => w[n]?
  | inf f, n => some (f n)

/-- Unfolded definition of `Word.get?`. -/
theorem get?_def (w : Word A) (n : ℕ) :
    w.get? n = match w with | fin l => l[n]? | inf f => some (f n) := by
  cases w <;> rfl

@[simp, grind =]
theorem get?_fin (w : List A) (n : ℕ) : (fin w).get? n = w[n]? := by rfl

@[simp, grind =]
theorem get?_inf (f : ℕ → A) (n : ℕ) : (inf f).get? n = some (f n) := by rfl

/-- Out-of-bounds indices remain `none` for larger positions. -/
theorem get?_eq_none_of_le {w : Word A} {m n : ℕ} (hmn : m ≤ n) (hm : w.get? m = none) :
    w.get? n = none := by
  cases w with
  | fin l =>
    rw [get?_fin] at hm ⊢
    exact List.getElem?_eq_none ((List.getElem?_eq_none_iff.mp hm).trans hmn)
  | inf f =>
    simp at hm

/-- Two words in `Word A` are equal if and only if they agree at every index `n : ℕ`. -/
@[ext]
theorem ext_get? {w v : Word A} (h : ∀ n : ℕ, w.get? n = v.get? n) : w = v := by
  cases w with
  | fin l₁ =>
    cases v with
    | fin l₂ =>
      congr 1
      exact List.ext_getElem? fun n ↦ h n
    | inf f₂ =>
      have h0 := h l₁.length
      simp at h0
  | inf f₁ =>
    cases v with
    | fin l₂ =>
      have h0 := h l₂.length
      simp at h0
    | inf f₂ =>
      congr 1
      funext n
      exact Option.some.inj (h n)

/-- Concatenation $w * v$ of a finite word `w : List A` with a word `v : Word A`. -/
def append : List A → Word A → Word A
  | l₁, fin l₂ => fin (l₁ ++ l₂)
  | l₁, inf f => inf fun n ↦ if h : n < l₁.length then l₁[n] else f (n - l₁.length)

/-- Unfolded definition of `Word.append`. -/
theorem append_def (l₁ : List A) (v : Word A) :
    append l₁ v = match v with
      | fin l₂ => fin (l₁ ++ l₂)
      | inf f => inf fun n ↦ if h : n < l₁.length then l₁[n] else f (n - l₁.length) := by
  cases v <;> rfl

@[simp, grind =]
theorem append_fin (l₁ l₂ : List A) : append l₁ (fin l₂) = fin (l₁ ++ l₂) := by rfl

@[simp, grind =]
theorem append_inf (l₁ : List A) (f : ℕ → A) :
    append l₁ (inf f) = inf fun n ↦ if h : n < l₁.length then l₁[n] else f (n - l₁.length) := by
  rfl

@[simp, grind =]
theorem nil_append (v : Word A) : append [] v = v := by
  cases v <;> simp

theorem append_fin_nil (l : List A) : append l (fin []) = fin l := by
  simp

@[simp, grind =]
theorem length_append (l : List A) (v : Word A) :
    (append l v).length = l.length + v.length := by
  cases v with
  | fin l₂ =>
    rw [append_fin, length_fin, length_fin, List.length_append]
    rfl
  | inf f =>
    rw [append_inf, length_inf, length_inf]
    rfl

@[simp, grind =]
theorem get?_append_left {l₁ : List A} (v : Word A) {n : ℕ} (hn : n < l₁.length) :
    (append l₁ v).get? n = some l₁[n] := by
  cases v with
  | fin l₂ =>
    simp only [append_fin, get?_fin, List.getElem?_append_left hn, List.getElem?_eq_getElem hn]
  | inf f =>
    simp [hn]

@[simp, grind =]
theorem get?_append_right (l₁ : List A) (v : Word A) {n : ℕ} (hn : l₁.length ≤ n) :
    (append l₁ v).get? n = v.get? (n - l₁.length) := by
  cases v with
  | fin l₂ =>
    simp only [append_fin, get?_fin, List.getElem?_append_right hn]
  | inf f =>
    have hnot : ¬ n < l₁.length := Nat.not_lt.mpr hn
    simp [hnot]

/-- Associativity of finite-prefix concatenation on `Word A`. -/
theorem append_assoc (l₁ l₂ : List A) (v : Word A) :
    append (l₁ ++ l₂) v = append l₁ (append l₂ v) := by
  refine ext_get? fun n ↦ ?_
  by_cases h1 : n < l₁.length
  · have h12 : n < (l₁ ++ l₂).length := by rw [List.length_append]; omega
    rw [get?_append_left v h12, get?_append_left _ h1]
    simp [List.getElem_append_left h1]
  · have h1' : l₁.length ≤ n := Nat.le_of_not_lt h1
    rw [get?_append_right l₁ _ h1']
    by_cases h2 : n - l₁.length < l₂.length
    · have h12 : n < (l₁ ++ l₂).length := by rw [List.length_append]; omega
      rw [get?_append_left v h12, get?_append_left v h2]
      simp [List.getElem_append_right h1']
    · have h2' : l₂.length ≤ n - l₁.length := Nat.le_of_not_lt h2
      have h12' : (l₁ ++ l₂).length ≤ n := by rw [List.length_append]; omega
      rw [get?_append_right (l₁ ++ l₂) v h12', get?_append_right l₂ v h2', List.length_append]
      congr 1
      omega

/-- The prefix of `w : Word A` consisting of its first `m` letters (or all of `w` if `|w| ≤ m`). -/
def take : ℕ → Word A → List A
  | m, fin l => l.take m
  | m, inf f => (List.range m).map f

/-- Unfolded definition of `Word.take`. -/
theorem take_def (m : ℕ) (w : Word A) :
    w.take m = match w with | fin l => l.take m | inf f => (List.range m).map f := by
  cases w <;> rfl

@[simp, grind =]
theorem take_fin (m : ℕ) (l : List A) : (fin l).take m = l.take m := by rfl

@[simp, grind =]
theorem take_inf (m : ℕ) (f : ℕ → A) : (inf f).take m = (List.range m).map f := by rfl

theorem length_take_le (m : ℕ) (w : Word A) : (w.take m).length ≤ m := by
  cases w <;> simp

theorem length_take_inf (m : ℕ) (f : ℕ → A) : ((inf f).take m).length = m := by
  simp

@[simp, grind =]
theorem get?_take (w : Word A) (m n : ℕ) :
    (w.take m)[n]? = if n < m then w.get? n else none := by
  cases w with
  | fin l =>
    rw [take_fin, get?_fin, List.getElem?_take]
  | inf f =>
    by_cases hn : n < m <;> simp [hn]

/-- The prefix $w[0, n] = w(0)\cdots w(n)$ of length `n + 1` of `w : Word A`. -/
def slicePrefix (w : Word A) (n : ℕ) : List A :=
  w.take (n + 1)

/-- Unfolded definition of `Word.slicePrefix`. -/
theorem slicePrefix_def (w : Word A) (n : ℕ) : w.slicePrefix n = w.take (n + 1) := by rfl

@[simp, grind =]
theorem slicePrefix_fin (l : List A) (n : ℕ) : (fin l).slicePrefix n = l.take (n + 1) := by rfl

@[simp, grind =]
theorem slicePrefix_inf (f : ℕ → A) (n : ℕ) :
    (inf f).slicePrefix n = (List.range (n + 1)).map f := by rfl

/-- If `w ≠ v` in `Word A`, there exists a natural number `n` where `w.get? n ≠ v.get? n`. -/
theorem exists_get?_ne_of_ne {w v : Word A} (h : w ≠ v) : ∃ n : ℕ, w.get? n ≠ v.get? n := by
  by_contra hall
  push Not at hall
  exact h (ext_get? hall)

/-- The first index `n` at which two distinct words `w ≠ v` in `Word A` disagree in `get?`. -/
noncomputable def firstDiff {w v : Word A} (h : w ≠ v) : ℕ := by
  classical
  exact Nat.find (exists_get?_ne_of_ne h)

/-- Specification of `Word.firstDiff`: `w` and `v` disagree at `firstDiff h`. -/
theorem get?_firstDiff_ne {w v : Word A} (h : w ≠ v) :
    w.get? (firstDiff h) ≠ v.get? (firstDiff h) := by
  classical
  exact Nat.find_spec (exists_get?_ne_of_ne h)

/-- Specification of `Word.firstDiff`: `w` and `v` agree at all indices strictly below
`firstDiff h`. -/
theorem get?_eq_of_lt_firstDiff {w v : Word A} (h : w ≠ v) {n : ℕ} (hn : n < firstDiff h) :
    w.get? n = v.get? n := by
  classical
  exact not_not.mp (Nat.find_min (exists_get?_ne_of_ne h) hn)

/-- Minimality characterization of `Word.firstDiff`. -/
theorem firstDiff_le_of_get?_ne {w v : Word A} (h : w ≠ v) {n : ℕ} (hn : w.get? n ≠ v.get? n) :
    firstDiff h ≤ n := by
  classical
  exact Nat.find_min' (exists_get?_ne_of_ne h) hn

/-- If `w` and `v` agree in `get?` for all `m < n`, then `n ≤ firstDiff h`. -/
theorem le_firstDiff_of_forall_lt {w v : Word A} (h : w ≠ v) {n : ℕ}
    (hm : ∀ m < n, w.get? m = v.get? m) : n ≤ firstDiff h := by
  by_contra hlt
  exact get?_firstDiff_ne h (hm (firstDiff h) (Nat.lt_of_not_ge hlt))

/-- The prefix ultrametric $\mathbf{d}_A(w, v)$ on $\widehat{A} = A^* \cup A^{\mathbb{N}}$, equal to
$0$ when $w = v$ and $2^{-\min \{n : w.\mathrm{get}?\, n \neq v.\mathrm{get}?\, n\}}$ when
$w \neq v$. -/
noncomputable def prefixDist (w v : Word A) : ℝ := by
  classical
  exact if h : w = v then 0 else (1 / 2 : ℝ) ^ firstDiff h

/-- Unfolded definition of `Word.prefixDist`. -/
theorem prefixDist_def (w v : Word A) :
    prefixDist w v = by
      classical
      exact if h : w = v then 0 else (1 / 2 : ℝ) ^ firstDiff h := by rfl

@[simp, grind =]
theorem prefixDist_self (w : Word A) : prefixDist w w = 0 := by
  classical
  simp [prefixDist_def]

theorem prefixDist_of_ne {w v : Word A} (h : w ≠ v) :
    prefixDist w v = (1 / 2 : ℝ) ^ firstDiff h := by
  classical
  simp [prefixDist_def, h]

theorem prefixDist_nonneg (w v : Word A) : 0 ≤ prefixDist w v := by
  by_cases h : w = v
  · subst h; simp
  · rw [prefixDist_of_ne h]
    positivity

theorem prefixDist_le_one (w v : Word A) : prefixDist w v ≤ 1 := by
  by_cases h : w = v
  · subst h; simp
  · rw [prefixDist_of_ne h]
    exact pow_le_one₀ (by norm_num) (by norm_num)

theorem prefixDist_comm (w v : Word A) : prefixDist w v = prefixDist v w := by
  by_cases h : w = v
  · subst h; simp
  · have h' : v ≠ w := Ne.symm h
    rw [prefixDist_of_ne h, prefixDist_of_ne h']
    congr 1
    exact Nat.le_antisymm
      (firstDiff_le_of_get?_ne h (Ne.symm (get?_firstDiff_ne h')))
      (firstDiff_le_of_get?_ne h' (Ne.symm (get?_firstDiff_ne h)))

theorem eq_of_prefixDist_eq_zero {w v : Word A} (h : prefixDist w v = 0) : w = v := by
  by_contra hne
  rw [prefixDist_of_ne hne] at h
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ firstDiff hne := by positivity
  linarith

/-- Ultrametric inequality for `Word.prefixDist`: $\mathbf{d}_A(x, z) \le \max(\mathbf{d}_A(x, y),
\mathbf{d}_A(y, z))$. -/
theorem prefixDist_triangle_max (x y z : Word A) :
    prefixDist x z ≤ max (prefixDist x y) (prefixDist y z) := by
  by_cases hxz : x = z
  · subst hxz
    simp [prefixDist_nonneg]
  · by_cases hxy : x = y
    · subst hxy
      simp [prefixDist_nonneg]
    · by_cases hyz : y = z
      · subst hyz
        simp [prefixDist_nonneg]
      · rw [prefixDist_of_ne hxz, prefixDist_of_ne hxy, prefixDist_of_ne hyz]
        by_cases hle : min (firstDiff hxy) (firstDiff hyz) ≤ firstDiff hxz
        · rcases le_total (firstDiff hxy) (firstDiff hyz) with h12 | h21
          · rw [min_eq_left h12] at hle
            exact le_max_of_le_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)
          · rw [min_eq_right h21] at hle
            exact le_max_of_le_right
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)
        · exfalso
          have hlt : firstDiff hxz < min (firstDiff hxy) (firstDiff hyz) :=
            Nat.lt_of_not_ge hle
          have h1 : x.get? (firstDiff hxz) = y.get? (firstDiff hxz) :=
            get?_eq_of_lt_firstDiff hxy (lt_of_lt_of_le hlt (min_le_left _ _))
          have h2 : y.get? (firstDiff hxz) = z.get? (firstDiff hxz) :=
            get?_eq_of_lt_firstDiff hyz (lt_of_lt_of_le hlt (min_le_right _ _))
          exact get?_firstDiff_ne hxz (h1.trans h2)

theorem prefixDist_triangle (x y z : Word A) :
    prefixDist x z ≤ prefixDist x y + prefixDist y z := by
  refine (prefixDist_triangle_max x y z).trans ?_
  exact max_le (le_add_of_nonneg_right (prefixDist_nonneg y z))
    (le_add_of_nonneg_left (prefixDist_nonneg x y))

/-- Metric space structure on `Word A` induced by `Word.prefixDist`. -/
noncomputable instance instMetricSpaceWord : MetricSpace (Word A) where
  dist := prefixDist
  dist_self := prefixDist_self
  dist_comm := prefixDist_comm
  dist_triangle := prefixDist_triangle
  eq_of_dist_eq_zero := eq_of_prefixDist_eq_zero
  edist_dist := fun _ _ ↦ rfl

/-- Ultrametric instance on `Word A`. -/
instance instIsUltrametricDistWord : IsUltrametricDist (Word A) where
  dist_triangle_max := prefixDist_triangle_max

@[simp, grind =]
theorem dist_eq_prefixDist (w v : Word A) : dist w v = prefixDist w v := by rfl

/-- Upper bound criterion for `Word.prefixDist`: $\mathbf{d}_A(w, v) \le 2^{-n}$ if and only if
`w.get? m = v.get? m` for all `m < n`. -/
theorem prefixDist_le_inv_two_pow_iff {w v : Word A} {n : ℕ} :
    prefixDist w v ≤ (1 / 2 : ℝ) ^ n ↔ ∀ m < n, w.get? m = v.get? m := by
  constructor
  · intro h m hm
    by_cases hwv : w = v
    · subst hwv; rfl
    · rw [prefixDist_of_ne hwv] at h
      have hle : n ≤ firstDiff hwv := by
        by_contra hlt
        have hstrict : (1 / 2 : ℝ) ^ n < (1 / 2 : ℝ) ^ firstDiff hwv :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_of_not_ge hlt)
        linarith
      exact get?_eq_of_lt_firstDiff hwv (lt_of_lt_of_le hm hle)
  · intro hm
    by_cases hwv : w = v
    · subst hwv; simp
    · rw [prefixDist_of_ne hwv]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_firstDiff_of_forall_lt hwv hm)

/-- Lower bound criterion for `Word.prefixDist`: if `w.get? h ≠ v.get? h`, then
$2^{-h} \le \mathbf{d}_A(w, v)$. -/
theorem inv_two_pow_le_prefixDist_of_get?_ne {w v : Word A} {h : ℕ}
    (hne : w.get? h ≠ v.get? h) : (1 / 2 : ℝ) ^ h ≤ prefixDist w v := by
  have hwv : w ≠ v := fun heq ↦ hne (heq ▸ rfl)
  rw [prefixDist_of_ne hwv]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (firstDiff_le_of_get?_ne hwv hne)

/-- Exact value of `Word.prefixDist` when `w` and `v` agree below `h` and disagree at `h`. -/
theorem prefixDist_eq_inv_two_pow {w v : Word A} {h : ℕ}
    (heq : ∀ m < h, w.get? m = v.get? m) (hne : w.get? h ≠ v.get? h) :
    prefixDist w v = (1 / 2 : ℝ) ^ h :=
  le_antisymm (prefixDist_le_inv_two_pow_iff.mpr heq) (inv_two_pow_le_prefixDist_of_get?_ne hne)

/-- Every word `w : Word A` is approximated within $2^{-n}$ by `Word.fin (w.take n)`. -/
theorem prefixDist_fin_take_le (w : Word A) (n : ℕ) :
    prefixDist (fin (w.take n)) w ≤ (1 / 2 : ℝ) ^ n := by
  rw [prefixDist_le_inv_two_pow_iff]
  intro m hm
  simp [hm]

/-- The set of finite words $A^*$ is dense in $(\widehat{A}, \mathbf{d}_A)$. -/
theorem denseRange_fin : DenseRange (fin : List A → Word A) := by
  rw [Metric.denseRange_iff]
  intro w r hr
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨w.take n, lt_of_le_of_lt ((prefixDist_comm w (fin (w.take n))).trans_le
    (prefixDist_fin_take_le w n)) hn⟩

private theorem eq_fin_of_prefixDist_lt {w : Word A} {l : List A}
    (h : prefixDist w (fin l) < (1 / 2 : ℝ) ^ (l.length + 1)) : w = fin l := by
  have hle : prefixDist w (fin l) ≤ (1 / 2 : ℝ) ^ (l.length + 1) := h.le
  rw [prefixDist_le_inv_two_pow_iff] at hle
  refine ext_get? fun k ↦ ?_
  by_cases hk : k ≤ l.length
  · exact hle k (Nat.lt_succ_of_le hk)
  · have hlen : w.get? l.length = none := by
      simpa using hle l.length (Nat.lt_succ_self l.length)
    have hwnone : w.get? k = none := get?_eq_none_of_le (Nat.le_of_not_ge hk) hlen
    have hlnone : (fin l).get? k = none := by
      rw [get?_fin]
      exact List.getElem?_eq_none (Nat.le_of_not_ge hk)
    exact hwnone.trans hlnone.symm

/-- The subspace $A^*$ of finite words is open in $(\widehat{A}, \mathbf{d}_A)$. -/
theorem isOpen_range_fin : IsOpen (Set.range (fin : List A → Word A)) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨l, rfl⟩
  refine ⟨(1 / 2 : ℝ) ^ (l.length + 1), by positivity, fun w hw ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_prefixDist] at hw
  exact ⟨l, (eq_fin_of_prefixDist_lt hw).symm⟩

/-- The subspace $A^{\mathbb{N}}$ of infinite words is closed in $(\widehat{A}, \mathbf{d}_A)$. -/
theorem isClosed_range_inf : IsClosed (Set.range (inf : (ℕ → A) → Word A)) := by
  have hcompl : (Set.range (inf : (ℕ → A) → Word A))ᶜ = Set.range (fin : List A → Word A) := by
    ext w
    cases w <;> simp
  rw [← isOpen_compl_iff, hcompl]
  exact isOpen_range_fin

/-- Completeness of $(\widehat{A}, \mathbf{d}_A)$. -/
instance completeSpace : CompleteSpace (Word A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  have hstab : ∀ m : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ k ≤ m, (u i).get? k = (u j).get? k := by
    intro m
    obtain ⟨N, hN⟩ := hu ((1 / 2 : ℝ) ^ (m + 1)) (by positivity)
    refine ⟨N, fun i hi j hj k hk ↦ ?_⟩
    have hdist : prefixDist (u i) (u j) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      (hN i hi j hj).le
    exact (prefixDist_le_inv_two_pow_iff.mp hdist) k (Nat.lt_succ_of_le hk)
  choose N hN using hstab
  let g : ℕ → Option A := fun m ↦ (u (N m)).get? m
  have hg_agree : ∀ m : ℕ, ∀ i ≥ N m, (u i).get? m = g m := fun m i hi ↦
    hN m i hi (N m) le_rfl m le_rfl
  have hg_mono : ∀ m n : ℕ, m ≤ n → g m = none → g n = none := by
    intro m n hmn hm
    let idx := max (N m) (N n)
    have h1 : (u idx).get? m = none := (hg_agree m idx (le_max_left _ _)).trans hm
    have h2 : (u idx).get? n = none := get?_eq_none_of_le hmn h1
    exact (hg_agree n idx (le_max_right _ _)).symm.trans h2
  classical
  let w : Word A :=
    if hnone : ∃ m : ℕ, g m = none then
      fin (List.ofFn fun k : Fin (Nat.find hnone) ↦
        Option.get (g k.1) (Option.ne_none_iff_isSome.mp (Nat.find_min hnone k.2)))
    else
      inf fun m ↦ Option.get (g m) (Option.ne_none_iff_isSome.mp (not_exists.mp hnone m))
  have hw : ∀ m : ℕ, w.get? m = g m := by
    intro m
    dsimp only [w]
    split_ifs with hnone
    · rw [get?_fin, List.getElem?_ofFn]
      split_ifs with hm
      · simp
      · exact (hg_mono (Nat.find hnone) m (Nat.le_of_not_lt hm) (Nat.find_spec hnone)).symm
    · rw [get?_inf, Option.some_get]
  refine ⟨w, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨(Finset.range n).sup N, fun i hi ↦ lt_of_le_of_lt ?_ hn⟩
  rw [dist_eq_prefixDist, prefixDist_le_inv_two_pow_iff]
  intro k hk
  have hkN : N k ≤ i :=
    le_trans (Finset.le_sup (f := N) (Finset.mem_range.mpr hk)) hi
  exact (hg_agree k i hkN).trans (hw k).symm

private theorem finite_list_length_le [Finite A] (n : ℕ) :
    {l : List A | l.length ≤ n}.Finite := by
  cases nonempty_fintype A
  let f : {l : List A | l.length ≤ n} → (Fin n → Option A) :=
    fun l i ↦ l.1[i.1]?
  have hf : Function.Injective f := by
    rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ heq
    refine Subtype.ext (List.ext_getElem? fun k ↦ ?_)
    by_cases hk : k < n
    · exact congrFun heq ⟨k, hk⟩
    · have hk' : n ≤ k := Nat.le_of_not_lt hk
      rw [List.getElem?_eq_none (hl₁.trans hk'), List.getElem?_eq_none (hl₂.trans hk')]
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-- Total boundedness of $(\widehat{A}, \mathbf{d}_A)$ when the alphabet `A` is finite. -/
theorem totallyBounded_univ [Finite A] : TotallyBounded (Set.univ : Set (Word A)) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨fin '' {l : List A | l.length ≤ n}, (finite_list_length_le n).image fin, ?_⟩
  intro w _
  rw [Set.mem_iUnion₂]
  refine ⟨fin (w.take n), ⟨w.take n, length_take_le n w, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_prefixDist, prefixDist_comm]
  exact lt_of_le_of_lt (prefixDist_fin_take_le w n) hn

/-- Compactness of $(\widehat{A}, \mathbf{d}_A)$ when the alphabet `A` is finite. -/
instance compactSpace [Finite A] : CompactSpace (Word A) := by
  rw [← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete]
  exact ⟨totallyBounded_univ, completeSpace_iff_isComplete_univ.mp inferInstance⟩

/-- For a finite alphabet `A`, $A^{\mathbb{N}}$ is a compact subspace of $(\widehat{A},
\mathbf{d}_A)$. -/
theorem isCompact_range_inf [Finite A] :
    IsCompact (Set.range (inf : (ℕ → A) → Word A)) :=
  isClosed_range_inf.isCompact

end Word

/-- The prefix ultrametric $\mathbf{d}_A$ restricted to infinite words $A^{\mathbb{N}}$. -/
noncomputable def infPrefixDist {A : Type*} (f g : ℕ → A) : ℝ :=
  Word.prefixDist (Word.inf f) (Word.inf g)

/-- Unfolded definition of `infPrefixDist`. -/
theorem infPrefixDist_def {A : Type*} :
    infPrefixDist (A := A) = fun f g ↦ Word.prefixDist (Word.inf f) (Word.inf g) := by rfl

theorem infPrefixDist_apply {A : Type*} (f g : ℕ → A) :
    infPrefixDist f g = Word.prefixDist (Word.inf f) (Word.inf g) := by rfl

@[simp, grind =]
theorem infPrefixDist_self {A : Type*} (f : ℕ → A) : infPrefixDist f f = 0 :=
  Word.prefixDist_self (Word.inf f)

theorem infPrefixDist_nonneg {A : Type*} (f g : ℕ → A) : 0 ≤ infPrefixDist f g :=
  Word.prefixDist_nonneg (Word.inf f) (Word.inf g)

theorem infPrefixDist_le_one {A : Type*} (f g : ℕ → A) : infPrefixDist f g ≤ 1 :=
  Word.prefixDist_le_one (Word.inf f) (Word.inf g)

theorem infPrefixDist_comm {A : Type*} (f g : ℕ → A) : infPrefixDist f g = infPrefixDist g f :=
  Word.prefixDist_comm (Word.inf f) (Word.inf g)

theorem eq_of_infPrefixDist_eq_zero {A : Type*} {f g : ℕ → A} (h : infPrefixDist f g = 0) :
    f = g :=
  Word.inf.inj (Word.eq_of_prefixDist_eq_zero h)

/-- Upper bound characterization of `infPrefixDist`: $\mathbf{d}_A(f, g) \le 2^{-n}$ if and only if
`f m = g m` for all `m < n`. -/
theorem infPrefixDist_le_inv_two_pow_iff {A : Type*} {f g : ℕ → A} {n : ℕ} :
    infPrefixDist f g ≤ (1 / 2 : ℝ) ^ n ↔ ∀ m < n, f m = g m := by
  rw [infPrefixDist_apply, Word.prefixDist_le_inv_two_pow_iff]
  simp

/-- Lower bound characterization of `infPrefixDist`: if `f h ≠ g h`, then $2^{-h} \le
\mathbf{d}_A(f, g)$. -/
theorem inv_two_pow_le_infPrefixDist_of_ne {A : Type*} {f g : ℕ → A} {h : ℕ} (hne : f h ≠ g h) :
    (1 / 2 : ℝ) ^ h ≤ infPrefixDist f g := by
  rw [infPrefixDist_apply]
  exact Word.inv_two_pow_le_prefixDist_of_get?_ne (by simp [hne])

/-- Exact value of `infPrefixDist`: if `f` and `g` agree below `h` and disagree at `h`, then
$\mathbf{d}_A(f, g) = 2^{-h}$. -/
theorem infPrefixDist_eq_inv_two_pow {A : Type*} {f g : ℕ → A} {h : ℕ}
    (heq : ∀ m < h, f m = g m) (hne : f h ≠ g h) :
    infPrefixDist f g = (1 / 2 : ℝ) ^ h :=
  le_antisymm (infPrefixDist_le_inv_two_pow_iff.mpr heq) (inv_two_pow_le_infPrefixDist_of_ne hne)

end Papers.arxiv_2404_13601

