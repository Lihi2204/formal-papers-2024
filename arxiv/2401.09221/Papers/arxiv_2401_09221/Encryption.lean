module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Zadok, Nadav Voloch, Noa Voloch-Bloch,
   Maor Meir Hajaj, "Multiple Subset Problem as an encryption scheme for communication",
   arXiv:2401.09221, https://arxiv.org/abs/2401.09221. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Papers.arxiv_2401_09221.Defs

import Mathlib.Data.List.TakeDrop

/-!
# MISSP Symmetric Encryption Scheme, Key Equivalence, and Dictionary Protocol

This module formalizes the MISSP cryptographic scheme and communication protocol from §3–§4 of
Zadok, Voloch, Voloch-Bloch, and Hajaj (*"Multiple Subset Problem as an encryption scheme for
communication"*, `arXiv:2401.09221`):

- Fixed-width base-`b` digit encoding/decoding (`fromDigits`, `toFixedDigits`) with exact
  round-trip bijections (`fromDigits_toFixedDigits`, `toFixedDigits_fromDigits`).
- Fixed-size chunking (`chunks`) and the two ciphertext decomposition orders from §3: sets first
  then items (`decomposeSetsFirst`, Fig. 1) vs. items first then sets (`decomposeItemsFirst`),
  proved identical on every ciphertext of length `n * m * d`
  (`decomposeSetsFirst_eq_decomposeItemsFirst`).
- Key-pair equivalence (`MISSPKey`, `keyFromND`, `keyFromMD`, `keyFromNM`, `keyPair_equivalence`):
  any two parameters from `{n, m, d}` uniquely recover the third from `|C| = n * m * d` and yield
  the exact same decrypted plaintext (`decryptWith_keyPair_eq`).
- Grid serialization (`serializeGrid`, Fig. 2), exact decryption (`decryptGrid`,
  `decryptCiphertext`), plaintext range bounds (`plaintext_range_of_digitGrid`), and
  non-injectivity (`not_injective_commonSubsetSums`, `not_injective_decryptCiphertext`).
- Constructive singular encryption (`constructSingularGrid`, `encryptPlaintext`) for all `d`-digit
  plaintexts under explicit parameter bounds (`isSingular_constructSingularGrid`,
  `decryptCiphertext_encryptPlaintext`), yielding a concrete instantiation of
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` (`misspEncScheme`).
- The §4 dictionary-based communication classes (`Sign`, `Dictionary`, `encryptMessage`,
  `decryptMessage`) with full round-trip correctness (`decryptMessage_encryptMessage`) and
  unconditional non-degenerate witnesses.

## Main definitions

- `Papers.arxiv_2401_09221.fromDigits`, `Papers.arxiv_2401_09221.toFixedDigits`,
  `Papers.arxiv_2401_09221.chunks`
- `Papers.arxiv_2401_09221.decomposeSetsFirst`, `Papers.arxiv_2401_09221.decomposeItemsFirst`,
  `Papers.arxiv_2401_09221.serializeGrid`
- `Papers.arxiv_2401_09221.MISSPKey`, `Papers.arxiv_2401_09221.ValidMISSPKey`,
  `Papers.arxiv_2401_09221.decryptGrid`, `Papers.arxiv_2401_09221.decryptCiphertext`
- `Papers.arxiv_2401_09221.constructSingularGrid`, `Papers.arxiv_2401_09221.encryptPlaintext`,
  `Papers.arxiv_2401_09221.misspEncScheme`
- `Papers.arxiv_2401_09221.Sign`, `Papers.arxiv_2401_09221.Dictionary`,
  `Papers.arxiv_2401_09221.encryptMessage`, `Papers.arxiv_2401_09221.decryptMessage`

## Main results

- `Papers.arxiv_2401_09221.decomposeSetsFirst_eq_decomposeItemsFirst`: order-invariance of 2D
  ciphertext decomposition (§3).
- `Papers.arxiv_2401_09221.keyPair_equivalence`,
  `Papers.arxiv_2401_09221.decryptWith_keyPair_eq`: equivalence of any two keys from `{n, m, d}`
  (§3).
- `Papers.arxiv_2401_09221.decryptCiphertext_serializeGrid`: decryption recovers the unique sum
  of any singular `d`-digit grid (§3).
- `Papers.arxiv_2401_09221.isSingular_constructSingularGrid`,
  `Papers.arxiv_2401_09221.decryptCiphertext_encryptPlaintext`: constructive encryption-decryption
  correctness for all `d`-digit plaintexts.
- `Papers.arxiv_2401_09221.decryptMessage_encryptMessage`: full dictionary protocol round-trip
  (§4).
-/

public section

namespace Papers.arxiv_2401_09221

/-! ### Fixed-Width Base-`b` Digit Encoding -/

/-- Interpret a big-endian list of digits `ds` in base `b`. -/
@[expose] def fromDigits (b : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d ↦ b * acc + d) 0

/-- Encode a natural number `x` as a big-endian list of exactly `d` base-`b` digits (zero-padded
on the left when `x < b ^ (d - 1)`). -/
@[expose] def toFixedDigits (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d + 1, x => toFixedDigits b d (x / b) ++ [x % b]

private theorem foldl_fromDigits_shift (b : ℕ) (ds : List ℕ) (init : ℕ) :
    ds.foldl (fun acc d ↦ b * acc + d) init = init * b ^ ds.length + fromDigits b ds := by
  induction ds generalizing init with
  | nil => simp [fromDigits]
  | cons c cs ih =>
    simp only [fromDigits, List.foldl_cons, List.length_cons, ih (b * init + c), ih c,
      Nat.mul_zero, Nat.zero_add, pow_succ]
    ring

/-- Positional value of a concatenated digit string. -/
theorem fromDigits_append (b : ℕ) (xs ys : List ℕ) :
    fromDigits b (xs ++ ys) = fromDigits b xs * b ^ ys.length + fromDigits b ys := by
  unfold fromDigits
  rw [List.foldl_append, foldl_fromDigits_shift]
  rfl

/-- Positional value of a single digit. -/
@[simp]
theorem fromDigits_singleton (b c : ℕ) : fromDigits b [c] = c := by
  simp [fromDigits]

/-- A list of base-`b` digits evaluates to strictly less than `b ^ ds.length`. -/
theorem fromDigits_lt_pow {b : ℕ} {ds : List ℕ} (hds : ∀ c ∈ ds, c < b) :
    fromDigits b ds < b ^ ds.length := by
  induction ds using List.reverseRecOn with
  | nil => simp [fromDigits]
  | append_singleton xs c ih =>
    rw [fromDigits_append, fromDigits_singleton, List.length_append, List.length_singleton,
      pow_one, pow_succ]
    have hxs := ih (fun a ha ↦ hds a (by simp [ha]))
    have hc : c < b := hds c (by simp)
    have hmul : fromDigits b xs * b + b ≤ b ^ xs.length * b := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right b hxs
    omega

/-- `toFixedDigits b d x` always produces a list of length `d`. -/
@[simp]
theorem length_toFixedDigits (b d x : ℕ) : (toFixedDigits b d x).length = d := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp [toFixedDigits, ih]

/-- Every digit emitted by `toFixedDigits b d x` is strictly less than `b` when `0 < b`. -/
theorem mem_toFixedDigits_lt {b : ℕ} (hb : 0 < b) (d x : ℕ) {c : ℕ}
    (hc : c ∈ toFixedDigits b d x) : c < b := by
  induction d generalizing x with
  | zero => simp [toFixedDigits] at hc
  | succ d ih =>
    simp only [toFixedDigits, List.mem_append, List.mem_singleton] at hc
    rcases hc with h | rfl
    · exact ih (x / b) h
    · exact Nat.mod_lt x hb

/-- Round-trip: decoding the `d`-digit base-`b` encoding of any `x < b ^ d` recovers `x`. -/
theorem fromDigits_toFixedDigits {b d x : ℕ} (hx : x < b ^ d) :
    fromDigits b (toFixedDigits b d x) = x := by
  induction d generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [toFixedDigits, fromDigits]
  | succ d ih =>
    have hb : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      subst hb0
      simp at hx
    rw [toFixedDigits, fromDigits_append, fromDigits_singleton, List.length_singleton, pow_one]
    have hdiv : x / b < b ^ d := by
      rw [Nat.div_lt_iff_lt_mul hb]
      simpa [pow_succ] using hx
    rw [ih hdiv]
    rw [mul_comm]
    exact Nat.div_add_mod x b

/-- Round-trip: encoding the value of any valid base-`b` digit list recovers the digit list. -/
theorem toFixedDigits_fromDigits {b : ℕ} (hb : 0 < b) {ds : List ℕ}
    (hds : ∀ c ∈ ds, c < b) : toFixedDigits b ds.length (fromDigits b ds) = ds := by
  induction ds using List.reverseRecOn with
  | nil => simp [toFixedDigits]
  | append_singleton xs c ih =>
    have hxs : ∀ a ∈ xs, a < b := fun a ha ↦ hds a (by simp [ha])
    have hc : c < b := hds c (by simp)
    rw [List.length_append, List.length_singleton, toFixedDigits, fromDigits_append,
      fromDigits_singleton, List.length_singleton, pow_one]
    have hdiv : (fromDigits b xs * b + c) / b = fromDigits b xs := by
      rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, add_zero]
    have hmod : (fromDigits b xs * b + c) % b = c := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    rw [hdiv, hmod, ih hxs]

/-! ### Fixed-Size Chunking and Decomposition Order-Invariance (§3) -/

/-- Fuel-bounded structurally recursive helper for fixed-size chunking. -/
@[expose] def chunksAux {α : Type*} (k : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, l => l.take k :: chunksAux k fuel (l.drop k)

/-- Partition a list into contiguous chunks of length `k` (returning `[]` when `k = 0`). Defined
via structural recursion on `l.length` so concrete decompositions evaluate by kernel reduction. -/
@[expose] def chunks {α : Type*} (k : ℕ) (l : List α) : List (List α) :=
  if 0 < k then chunksAux k l.length l else []

private theorem chunksAux_eq_of_le {α : Type*} {k : ℕ} (hk : 0 < k) :
    ∀ {f₁ f₂ : ℕ} {l : List α}, l.length ≤ f₁ → l.length ≤ f₂ →
      chunksAux k f₁ l = chunksAux k f₂ l := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ l h₁ _
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    cases f₂ <;> rfl
  | succ f₁ ih =>
    intro f₂ l h₁ h₂
    cases l with
    | nil => cases f₂ <;> rfl
    | cons a as =>
      cases f₂ with
      | zero => simp at h₂
      | succ f₂ =>
        simp only [chunksAux, List.cons.injEq, true_and]
        have hdrop₁ : ((a :: as).drop k).length ≤ f₁ := by
          simp only [List.length_drop, List.length_cons] at h₁ ⊢
          omega
        have hdrop₂ : ((a :: as).drop k).length ≤ f₂ := by
          simp only [List.length_drop, List.length_cons] at h₂ ⊢
          omega
        exact ih hdrop₁ hdrop₂

private theorem chunks_cons_unfold {α : Type*} {k : ℕ} (hk : 0 < k) {l : List α} (hne : l ≠ []) :
    chunks k l = l.take k :: chunks k (l.drop k) := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons a as =>
    simp only [chunks, hk, ↓reduceIte, List.length_cons, chunksAux, List.cons.injEq, true_and]
    have hdrop : ((a :: as).drop k).length ≤ as.length := by
      simp only [List.length_drop, List.length_cons]
      omega
    exact chunksAux_eq_of_le hk hdrop le_rfl

/-- Chunking the empty list yields `[]`. -/
@[simp]
theorem chunks_nil {α : Type*} (k : ℕ) : chunks k ([] : List α) = [] := by
  unfold chunks
  split_ifs <;> rfl

/-- Chunking `u ++ v` when `u.length = k > 0` peels off `u` as the first chunk. -/
theorem chunks_append_exact {α : Type*} {k : ℕ} (hk : 0 < k) {u v : List α}
    (hu : u.length = k) : chunks k (u ++ v) = u :: chunks k v := by
  have hne : u ++ v ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp [hu] at this
    omega
  rw [chunks_cons_unfold hk hne, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega), List.drop_append_of_le_length (by omega),
    List.drop_of_length_le (by omega), List.nil_append]

/-- Chunking distributes over `u ++ v` whenever `k` divides `u.length`. -/
theorem chunks_append_mul {α : Type*} {k m : ℕ} (hk : 0 < k) {u v : List α}
    (hu : u.length = m * k) : chunks k (u ++ v) = chunks k u ++ chunks k v := by
  induction m generalizing u with
  | zero =>
    have hnil : u = [] := List.eq_nil_of_length_eq_zero (by simpa using hu)
    subst hnil
    simp
  | succ m ih =>
    have htake : (u.take k).length = k := by
      rw [List.length_take]
      have : k ≤ (m + 1) * k := by nlinarith
      omega
    have hdrop : (u.drop k).length = m * k := by
      rw [List.length_drop, hu, Nat.succ_mul]
      omega
    have hsplit : u = u.take k ++ u.drop k := (List.take_append_drop k u).symm
    conv_lhs => rw [hsplit, List.append_assoc]
    conv_rhs => rw [hsplit]
    rw [chunks_append_exact hk htake, chunks_append_exact hk htake, ih hdrop, List.cons_append]

private theorem chunksAux_map {α β : Type*} (k : ℕ) (f : α → β) :
    ∀ (fuel : ℕ) (l : List α),
      chunksAux k fuel (l.map f) = (chunksAux k fuel l).map (List.map f) := by
  intro fuel
  induction fuel with
  | zero => intro l; rfl
  | succ fuel ih =>
    intro l
    cases l with
    | nil => rfl
    | cons a as =>
      simp only [List.map_cons, chunksAux, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · simp [List.map_take]
      · rw [← ih, ← List.map_cons, List.map_drop]

/-- Chunking commutes with `List.map`. -/
theorem chunks_map {α β : Type*} (k : ℕ) (f : α → β) (l : List α) :
    chunks k (l.map f) = (chunks k l).map (List.map f) := by
  unfold chunks
  split_ifs
  · simp only [List.length_map, chunksAux_map]
  · rfl

private theorem flatten_chunksAux {α : Type*} {k : ℕ} (hk : 0 < k) :
    ∀ (fuel : ℕ) (l : List α), l.length ≤ fuel → (chunksAux k fuel l).flatten = l := by
  intro fuel
  induction fuel with
  | zero =>
    intro l hl
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    rfl
  | succ fuel ih =>
    intro l hl
    cases l with
    | nil => rfl
    | cons a as =>
      simp only [chunksAux, List.flatten_cons]
      have hdrop : ((a :: as).drop k).length ≤ fuel := by
        simp only [List.length_drop, List.length_cons] at hl ⊢
        omega
      rw [ih _ hdrop, List.take_append_drop]

/-- Flattening `chunks k l` recovers `l` whenever `0 < k`. -/
theorem flatten_chunks {α : Type*} {k : ℕ} (hk : 0 < k) (l : List α) :
    (chunks k l).flatten = l := by
  simp only [chunks, hk, ↓reduceIte]
  exact flatten_chunksAux hk l.length l le_rfl

/-- Chunking a flattened list of equal-length chunks recovers the original chunks. -/
theorem chunks_flatten_of_length {α : Type*} {k : ℕ} (hk : 0 < k) {ls : List (List α)}
    (hlen : ∀ l ∈ ls, l.length = k) : chunks k ls.flatten = ls := by
  induction ls with
  | nil => simp
  | cons u us ih =>
    rw [List.flatten_cons, chunks_append_exact hk (hlen u (by simp)),
      ih (fun l hl ↦ hlen l (by simp [hl]))]

/-- Length of `chunks k l` when `l.length = n * k`. -/
theorem length_chunks {α : Type*} {k n : ℕ} (hk : 0 < k) {l : List α}
    (hl : l.length = n * k) : (chunks k l).length = n := by
  induction n generalizing l with
  | zero =>
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst hnil
    simp
  | succ n ih =>
    have htake : (l.take k).length = k := by
      rw [List.length_take]
      have : k ≤ (n + 1) * k := by nlinarith
      omega
    have hdrop : (l.drop k).length = n * k := by
      rw [List.length_drop, hl, Nat.succ_mul]
      omega
    have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
    rw [hsplit, chunks_append_exact hk htake, List.length_cons, ih hdrop]

/-- Every chunk in `chunks k l` has length `k` when `l.length = n * k`. -/
theorem length_mem_chunks {α : Type*} {k n : ℕ} (hk : 0 < k) {l : List α}
    (hl : l.length = n * k) {c : List α} (hc : c ∈ chunks k l) : c.length = k := by
  induction n generalizing l with
  | zero =>
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst hnil
    simp at hc
  | succ n ih =>
    have htake : (l.take k).length = k := by
      rw [List.length_take]
      have : k ≤ (n + 1) * k := by nlinarith
      omega
    have hdrop : (l.drop k).length = n * k := by
      rw [List.length_drop, hl, Nat.succ_mul]
      omega
    have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
    rw [hsplit, chunks_append_exact hk htake] at hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact htake
    · exact ih hdrop hc'

/-- **Chunking associativity**: splitting a list of length `n * m * d` into `n` blocks of length
`m * d` and subdividing each block into `m` chunks of length `d` produces the exact same 2D list
as first splitting into `n * m` chunks of length `d` and grouping them into `n` blocks of length
`m`. -/
theorem chunks_mul_eq_chunks_chunks {α : Type*} {n m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    {l : List α} (hl : l.length = n * m * d) :
    (chunks (m * d) l).map (chunks d) = chunks m (chunks d l) := by
  have hmd : 0 < m * d := Nat.mul_pos hm hd
  induction n generalizing l with
  | zero =>
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst hnil
    simp
  | succ n ih =>
    have htake : (l.take (m * d)).length = m * d := by
      rw [List.length_take]
      have : m * d ≤ (n + 1) * m * d := by
        rw [Nat.succ_mul, Nat.add_mul]
        omega
      omega
    have hdrop : (l.drop (m * d)).length = n * m * d := by
      rw [List.length_drop, hl, Nat.succ_mul, Nat.add_mul]
      omega
    have hsplit : l = l.take (m * d) ++ l.drop (m * d) := (List.take_append_drop (m * d) l).symm
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    rw [chunks_append_exact hmd htake, List.map_cons,
      chunks_append_mul hd htake, chunks_append_exact hm (length_chunks hd htake), ih hdrop]

/-- **Stage-1-then-Stage-2 (Sets-First) Decomposition** (`arXiv:2401.09221`, §3, Fig. 1): first
split ciphertext digit string `C` into sets of length `m * d`, then parse each `d`-digit block
as a base-`b` integer. -/
@[expose] def decomposeSetsFirst (b m d : ℕ) (C : List ℕ) : List (List ℕ) :=
  (chunks (m * d) C).map fun setDigits ↦ (chunks d setDigits).map (fromDigits b)

/-- **Items-First Decomposition** (`arXiv:2401.09221`, §3): first parse all `d`-digit integers
from `C`, then group them into sets of size `m`. -/
@[expose] def decomposeItemsFirst (b m d : ℕ) (C : List ℕ) : List (List ℕ) :=
  chunks m ((chunks d C).map (fromDigits b))

/-- **Order-Invariance of 2D Ciphertext Decomposition** (`arXiv:2401.09221`, §3): decomposing a
ciphertext of length `n * m * d` by sets first yields the exact same 2D integer grid as
decomposing by items first. -/
theorem decomposeSetsFirst_eq_decomposeItemsFirst {b n m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    {C : List ℕ} (hC : C.length = n * m * d) :
    decomposeSetsFirst b m d C = decomposeItemsFirst b m d C := by
  unfold decomposeSetsFirst decomposeItemsFirst
  rw [chunks_map, ← chunks_mul_eq_chunks_chunks hm hd hC, List.map_map]
  rfl

/-- Serialize an `n × m` grid of integers into a flat base-`b` ciphertext digit string of fixed
width `d` per item (`arXiv:2401.09221`, §3, Fig. 2). -/
@[expose] def serializeGrid (b d : ℕ) (grid : List (List ℕ)) : List ℕ :=
  grid.flatten.flatMap (toFixedDigits b d)

/-- Serializing the empty grid produces the empty digit string. -/
@[simp]
theorem serializeGrid_nil (b d : ℕ) : serializeGrid b d [] = [] := rfl

/-- Serializing `row :: rows` concatenates the fixed-width encoding of `row` with the serialization
of `rows`. -/
theorem serializeGrid_cons (b d : ℕ) (row : List ℕ) (rows : List (List ℕ)) :
    serializeGrid b d (row :: rows) =
      row.flatMap (toFixedDigits b d) ++ serializeGrid b d rows := by
  simp [serializeGrid, List.flatten_cons, List.flatMap_append]

/-- Sets-first decomposition distributes over concatenation at multiples of `m * d`. -/
theorem decomposeSetsFirst_append {b m d k : ℕ} (hm : 0 < m) (hd : 0 < d) {u v : List ℕ}
    (hu : u.length = k * (m * d)) :
    decomposeSetsFirst b m d (u ++ v) =
      decomposeSetsFirst b m d u ++ decomposeSetsFirst b m d v := by
  unfold decomposeSetsFirst
  rw [chunks_append_mul (Nat.mul_pos hm hd) hu, List.map_append]

/-- Ciphertext length identity `|C| = n * m * d` (`arXiv:2401.09221`, §3). -/
theorem length_serializeGrid {b n m d : ℕ} {grid : List (List ℕ)}
    (hn : grid.length = n) (hm : ∀ row ∈ grid, row.length = m) :
    (serializeGrid b d grid).length = n * m * d := by
  unfold serializeGrid
  set flat := grid.flatten
  rw [List.length_flatMap]
  have hmap : flat.map (fun x ↦ (toFixedDigits b d x).length) =
      List.replicate flat.length d := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_replicate]
    · intro i hi _
      simp only [List.getElem_map, length_toFixedDigits, List.getElem_replicate]
  rw [hmap, List.sum_replicate, smul_eq_mul]
  have hflat : flat.length = n * m := by
    dsimp only [flat]
    rw [List.length_flatten]
    have hmap2 : grid.map List.length = List.replicate n m := by
      apply List.ext_getElem
      · simp [hn]
      · intro i hi _
        have hi' : i < grid.length := by simpa using hi
        simp [hm _ (List.getElem_mem hi')]
    rw [hmap2, List.sum_replicate, smul_eq_mul]
  rw [hflat]

/-- Every digit emitted by `serializeGrid b d grid` is strictly less than `b` when `0 < b`. -/
theorem mem_serializeGrid_lt {b d : ℕ} (hb : 0 < b) {grid : List (List ℕ)} {c : ℕ}
    (hc : c ∈ serializeGrid b d grid) : c < b := by
  simp only [serializeGrid, List.mem_flatMap] at hc
  rcases hc with ⟨x, -, hcx⟩
  exact mem_toFixedDigits_lt hb d x hcx

/-- Left inverse: decomposing a serialized `n × m` grid of integers `< b ^ d` recovers the exact
grid (Fig. 1 ↔ Fig. 2). -/
theorem decomposeSetsFirst_serializeGrid {b m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    {grid : List (List ℕ)} (hrows : ∀ row ∈ grid, row.length = m)
    (hbound : ∀ row ∈ grid, ∀ x ∈ row, x < b ^ d) :
    decomposeSetsFirst b m d (serializeGrid b d grid) = grid := by
  have hlen : (serializeGrid b d grid).length = grid.length * m * d :=
    length_serializeGrid rfl hrows
  rw [decomposeSetsFirst_eq_decomposeItemsFirst hm hd hlen]
  unfold decomposeItemsFirst serializeGrid
  set flat := grid.flatten
  have hchunks_d : chunks d (flat.flatMap (toFixedDigits b d)) =
      flat.map (toFixedDigits b d) := by
    have hflat_eq : flat.flatMap (toFixedDigits b d) = (flat.map (toFixedDigits b d)).flatten := by
      induction flat with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rw [hflat_eq]
    exact chunks_flatten_of_length hd fun l hl ↦ by
      rcases List.mem_map.mp hl with ⟨x, -, rfl⟩
      exact length_toFixedDigits b d x
  rw [hchunks_d, List.map_map]
  have hdecode : flat.map (fromDigits b ∘ toFixedDigits b d) = flat := by
    apply List.ext_getElem (by simp only [List.length_map])
    intro i hi hi'
    have hx : flat[i]'hi' ∈ grid.flatten := List.getElem_mem hi'
    obtain ⟨row, hrow, hxrow⟩ := List.mem_flatten.mp hx
    simp only [List.getElem_map, Function.comp_apply]
    exact fromDigits_toFixedDigits (hbound row hrow _ hxrow)
  rw [hdecode]
  exact chunks_flatten_of_length hm hrows

/-- Right inverse: serializing a decomposed valid base-`b` ciphertext of length `n * m * d`
recovers the exact ciphertext. -/
theorem serializeGrid_decomposeSetsFirst {b n m d : ℕ} (hb : 0 < b) (hm : 0 < m) (hd : 0 < d)
    {C : List ℕ} (hC : C.length = n * m * d) (hdig : ∀ c ∈ C, c < b) :
    serializeGrid b d (decomposeSetsFirst b m d C) = C := by
  rw [decomposeSetsFirst_eq_decomposeItemsFirst hm hd hC]
  unfold serializeGrid decomposeItemsFirst
  rw [flatten_chunks hm, List.flatMap_map]
  have hC' : C.length = (n * m) * d := by simpa [Nat.mul_assoc] using hC
  have hflat : (chunks d C).flatMap (fun ds ↦ toFixedDigits b d (fromDigits b ds)) =
      (chunks d C).flatten := by
    rw [List.flatten_eq_flatMap]
    refine List.flatMap_congr fun ds hds ↦ ?_
    have hdslen : ds.length = d := length_mem_chunks hd hC' hds
    have hds_lt : ∀ c ∈ ds, c < b := by
      intro c hc
      have hcC : c ∈ (chunks d C).flatten := List.mem_flatten.mpr ⟨ds, hds, hc⟩
      rw [flatten_chunks hd] at hcC
      exact hdig c hcC
    rw [← hdslen]
    exact toFixedDigits_fromDigits hb hds_lt
  rw [hflat, flatten_chunks hd]

/-! ### Key-Pair Equivalence (`|C| = n * m * d`, §3) -/

/-- The full private parameter triple `(n, m, d)` for MISSP encryption (`arXiv:2401.09221`, §3):
`numSets = n` sets, `setSize = m` items per set, `digitCount = d` digits per item. -/
@[ext]
structure MISSPKey where
  /-- Number of sets `n`. -/
  numSets : ℕ
  /-- Number of items in each set `m`. -/
  setSize : ℕ
  /-- Number of base-`b` digits in each item `d`. -/
  digitCount : ℕ
  /-- `n > 0`. -/
  numSets_pos : 0 < numSets
  /-- `m > 0`. -/
  setSize_pos : 0 < setSize
  /-- `d > 0`. -/
  digitCount_pos : 0 < digitCount
  deriving DecidableEq

/-- The ciphertext digit length `|C| = n * m * d` determined by a key (`arXiv:2401.09221`, §3). -/
@[expose] def MISSPKey.cipherLen (k : MISSPKey) : ℕ :=
  k.numSets * k.setSize * k.digitCount

/-- Recover `(n, m, d)` from ciphertext length `L` and private key pair `(n, d)` (§3). -/
@[expose] def keyFromND (L n d : ℕ) : ℕ × ℕ × ℕ := (n, L / (n * d), d)

/-- Recover `(n, m, d)` from ciphertext length `L` and private key pair `(m, d)` (§3). -/
@[expose] def keyFromMD (L m d : ℕ) : ℕ × ℕ × ℕ := (L / (m * d), m, d)

/-- Recover `(n, m, d)` from ciphertext length `L` and private key pair `(n, m)` (§3). -/
@[expose] def keyFromNM (L n m : ℕ) : ℕ × ℕ × ℕ := (n, m, L / (n * m))

/-- **Key-Pair Equivalence** (`arXiv:2401.09221`, §3): given `|C| = n * m * d`, any two of the
three parameters `{n, m, d}` uniquely determine the third. -/
theorem keyPair_equivalence (k : MISSPKey) :
    keyFromND k.cipherLen k.numSets k.digitCount = (k.numSets, k.setSize, k.digitCount) ∧
    keyFromMD k.cipherLen k.setSize k.digitCount = (k.numSets, k.setSize, k.digitCount) ∧
    keyFromNM k.cipherLen k.numSets k.setSize = (k.numSets, k.setSize, k.digitCount) := by
  have hnd : 0 < k.numSets * k.digitCount := Nat.mul_pos k.numSets_pos k.digitCount_pos
  have hmd : 0 < k.setSize * k.digitCount := Nat.mul_pos k.setSize_pos k.digitCount_pos
  have hnm : 0 < k.numSets * k.setSize := Nat.mul_pos k.numSets_pos k.setSize_pos
  refine ⟨?_, ?_, ?_⟩
  · simp only [keyFromND, MISSPKey.cipherLen]
    have hEq : k.numSets * k.setSize * k.digitCount = k.setSize * (k.numSets * k.digitCount) := by
      ring
    rw [hEq, Nat.mul_div_cancel _ hnd]
  · simp only [keyFromMD, MISSPKey.cipherLen]
    have hEq : k.numSets * k.setSize * k.digitCount = k.numSets * (k.setSize * k.digitCount) := by
      ring
    rw [hEq, Nat.mul_div_cancel _ hmd]
  · simp only [keyFromNM, MISSPKey.cipherLen]
    have hEq : k.numSets * k.setSize * k.digitCount = k.digitCount * (k.numSets * k.setSize) := by
      ring
    rw [hEq, Nat.mul_div_cancel _ hnm]

/-! ### Decryption, Singularity, Plaintext Bounds, and Non-Injectivity (§2–§3) -/

/-- Decrypt a 2D integer grid by solving MISSP and enforcing the singularity constraint (§3):
returns `some s` if `s` is the unique common nonempty subset sum, and `none` otherwise. -/
@[expose] def decryptGrid (grid : List (List ℕ)) : Option ℕ :=
  match solveMISSP grid with
  | [s] => some s
  | _ => none

/-- `decryptGrid grid = some s` if and only if `grid` satisfies the singularity constraint with
unique plaintext `s`. -/
theorem decryptGrid_eq_some_iff {grid : List (List ℕ)} {s : ℕ} :
    decryptGrid grid = some s ↔ IsSingular ⟨grid⟩ s := by
  rw [isSingular_iff_solveMISSP_eq_singleton]
  unfold decryptGrid
  cases solveMISSP grid with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b rest' => simp

/-- Decrypt a base-`b` ciphertext digit string `C` using parameters `(m, d)`. -/
@[expose] def decryptCiphertext (b m d : ℕ) (C : List ℕ) : Option ℕ :=
  if 0 < b && 0 < m && 0 < d && !C.isEmpty && (C.length % (m * d) == 0) &&
      C.all (fun c ↦ decide (c < b)) then
    decryptGrid (decomposeSetsFirst b m d C)
  else
    none

/-- Decrypt a base-`b` ciphertext digit string `C` using private key pair `(n, d)` (§3, Fig. 1). -/
@[expose] def decryptWithND (b n d : ℕ) (C : List ℕ) : Option ℕ :=
  if 0 < n && 0 < d && (C.length % (n * d) == 0) then
    decryptCiphertext b (C.length / (n * d)) d C
  else
    none

/-- Decrypt a base-`b` ciphertext digit string `C` using private key pair `(n, m)` (§3). -/
@[expose] def decryptWithNM (b n m : ℕ) (C : List ℕ) : Option ℕ :=
  if 0 < n && 0 < m && (C.length % (n * m) == 0) then
    decryptCiphertext b m (C.length / (n * m)) C
  else
    none

/-- **Decryption Equivalence Across Key Pairs** (`arXiv:2401.09221`, §3): on any ciphertext of
length `k.cipherLen`, decrypting with `(n, d)`, `(m, d)`, or `(n, m)` produces the exact same
result. -/
theorem decryptWith_keyPair_eq (b : ℕ) (k : MISSPKey) {C : List ℕ} (hC : C.length = k.cipherLen) :
    decryptWithND b k.numSets k.digitCount C = decryptCiphertext b k.setSize k.digitCount C ∧
    decryptWithNM b k.numSets k.setSize C = decryptCiphertext b k.setSize k.digitCount C := by
  have hnd : 0 < k.numSets * k.digitCount := Nat.mul_pos k.numSets_pos k.digitCount_pos
  have hnm : 0 < k.numSets * k.setSize := Nat.mul_pos k.numSets_pos k.setSize_pos
  have hEq1 : k.cipherLen = k.setSize * (k.numSets * k.digitCount) := by
    simp only [MISSPKey.cipherLen]; ring
  have hEq2 : k.cipherLen = k.digitCount * (k.numSets * k.setSize) := by
    simp only [MISSPKey.cipherLen]; ring
  constructor
  · unfold decryptWithND
    rw [hC, hEq1, Nat.mul_mod_left, Nat.mul_div_cancel _ hnd]
    simp [k.numSets_pos, k.digitCount_pos]
  · unfold decryptWithNM
    rw [hC, hEq2, Nat.mul_mod_left, Nat.mul_div_cancel _ hnm]
    simp [k.numSets_pos, k.setSize_pos]

/-- Exact characterization of successful ciphertext decryption. -/
theorem decryptCiphertext_eq_some_iff {b m d : ℕ} {C : List ℕ} {s : ℕ} :
    decryptCiphertext b m d C = some s ↔
      0 < b ∧ 0 < m ∧ 0 < d ∧ C ≠ [] ∧ (m * d) ∣ C.length ∧ (∀ c ∈ C, c < b) ∧
        IsSingular ⟨decomposeSetsFirst b m d C⟩ s := by
  unfold decryptCiphertext
  by_cases hcond : (0 < b && 0 < m && 0 < d && !C.isEmpty && (C.length % (m * d) == 0) &&
      C.all (fun c ↦ decide (c < b))) = true
  · simp only [hcond, ↓reduceIte, decryptGrid_eq_some_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, beq_iff_eq, List.all_eq_true] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hb, hm⟩, hd⟩, hne⟩, hmod⟩, hall⟩
    exact ⟨fun hs ↦ ⟨hb, hm, hd, hne, Nat.dvd_of_mod_eq_zero hmod, hall, hs⟩,
      fun h ↦ h.2.2.2.2.2.2⟩
  · have hfalse : (0 < b && 0 < m && 0 < d && !C.isEmpty && (C.length % (m * d) == 0) &&
        C.all (fun c ↦ decide (c < b))) = false := Bool.eq_false_iff.mpr hcond
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    refine iff_of_false (by simp) ?_
    rintro ⟨hb, hm, hd, hne, hdvd, hall, -⟩
    apply hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, beq_iff_eq, List.all_eq_true]
    exact ⟨⟨⟨⟨⟨hb, hm⟩, hd⟩, hne⟩, Nat.mod_eq_zero_of_dvd hdvd⟩, hall⟩

/-- **Decryption Soundness for Serialized Singular Grids** (`arXiv:2401.09221`, §3): serializing
any singular `n × m` grid of integers `< b ^ d` and decrypting with `(m, d)` recovers `s`. -/
theorem decryptCiphertext_serializeGrid {b : ℕ} (hb : 0 < b) (k : MISSPKey)
    {grid : List (List ℕ)} (hn : grid.length = k.numSets)
    (hm : ∀ row ∈ grid, row.length = k.setSize)
    (hbound : ∀ row ∈ grid, ∀ x ∈ row, x < b ^ k.digitCount)
    {s : ℕ} (hsing : IsSingular ⟨grid⟩ s) :
    decryptCiphertext b k.setSize k.digitCount (serializeGrid b k.digitCount grid) = some s := by
  rw [decryptCiphertext_eq_some_iff]
  have hlen : (serializeGrid b k.digitCount grid).length =
      k.numSets * k.setSize * k.digitCount :=
    length_serializeGrid hn hm
  have hne : serializeGrid b k.digitCount grid ≠ [] := by
    intro hnil
    have h0 := congrArg List.length hnil
    rw [hlen, List.length_nil] at h0
    have hpos : 0 < k.numSets * k.setSize * k.digitCount :=
      Nat.mul_pos (Nat.mul_pos k.numSets_pos k.setSize_pos) k.digitCount_pos
    omega
  have hdvd : k.setSize * k.digitCount ∣ (serializeGrid b k.digitCount grid).length := by
    rw [hlen]
    exact ⟨k.numSets, by ring⟩
  refine ⟨hb, k.setSize_pos, k.digitCount_pos, hne, hdvd,
    fun c hc ↦ mem_serializeGrid_lt hb hc, ?_⟩
  rwa [decomposeSetsFirst_serializeGrid k.setSize_pos k.digitCount_pos hm hbound]

/-- Plaintext range bounds for `d`-digit base-`b` grids: every common nonempty subset sum `s`
satisfies `b ^ (d - 1) ≤ s ≤ m * (b ^ d - 1)`. -/
theorem plaintext_range_of_digitGrid {b m d : ℕ} {grid : List (List ℕ)}
    (hrows : ∀ row ∈ grid, row.length = m)
    (hdig : ∀ row ∈ grid, ∀ x ∈ row, b ^ (d - 1) ≤ x ∧ x < b ^ d)
    {s : ℕ} (hs : IsCommonSubsetSum ⟨grid⟩ s) :
    b ^ (d - 1) ≤ s ∧ s ≤ m * (b ^ d - 1) := by
  cases hgrid : grid with
  | nil => exact ((isCommonSubsetSum_iff.mp hs).1 hgrid).elim
  | cons row rest =>
    have hrow_mem : row ∈ grid := by simp [hgrid]
    have hlow : b ^ (d - 1) ≤ s :=
      le_of_forall_le_of_isCommonSubsetSum hs hrow_mem (fun a ha ↦ (hdig row hrow_mem a ha).1)
    have hsum_le : row.sum ≤ m * (b ^ d - 1) := by
      have hle_each : ∀ a ∈ row, a ≤ b ^ d - 1 := fun a ha ↦ by
        have := (hdig row hrow_mem a ha).2
        omega
      have h := List.sum_le_length_nsmul row (b ^ d - 1) hle_each
      simpa only [smul_eq_mul, hrows row hrow_mem] using h
    exact ⟨hlow, (le_sum_of_isCommonSubsetSum hs hrow_mem).trans hsum_le⟩

/-- **Non-injectivity of MISSP common sums** (`arXiv:2401.09221`, §2): distinct MISSP instances
can have the exact same unique common subset sum (e.g., swapping rows). -/
theorem not_injective_commonSubsetSums : ¬ Function.Injective commonSubsetSums := by
  intro hinj
  let x₁ : MISSPInstance := ⟨[[10, 20], [10, 21]]⟩
  let x₂ : MISSPInstance := ⟨[[10, 21], [10, 20]]⟩
  have heq : commonSubsetSums x₁ = commonSubsetSums x₂ := by
    ext s
    simp only [mem_commonSubsetSums_iff, isCommonSubsetSum_iff, x₁, x₂, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨-, hall⟩
      exact ⟨by simp, fun A hA ↦ hall A hA.symm⟩
    · rintro ⟨-, hall⟩
      exact ⟨by simp, fun A hA ↦ hall A hA.symm⟩
  have hne : x₁ ≠ x₂ := by
    intro h
    have hsets := congrArg MISSPInstance.sets h
    simp [x₁, x₂] at hsets
  exact hne (hinj heq)

/-- **Non-injectivity of MISSP decryption**: distinct valid ciphertexts under the same key can
decrypt to the same plaintext `s`. -/
theorem not_injective_decryptCiphertext :
    ∃ C₁ C₂ : List ℕ, C₁ ≠ C₂ ∧ C₁.length = 8 ∧ C₂.length = 8 ∧
      decryptCiphertext 10 2 2 C₁ = some 10 ∧ decryptCiphertext 10 2 2 C₂ = some 10 := by
  refine ⟨[1, 0, 2, 0, 1, 0, 2, 1], [1, 0, 2, 1, 1, 0, 2, 0], by decide, rfl, rfl, rfl, rfl⟩

/-! ### Constructive Singular Encryption for All `d`-Digit Plaintexts (§3) -/

/-- Construct an explicit `n × m` grid of `d`-digit base-`b` integers whose unique common nonempty
subset sum is `s`: row 1 is `[s, u, ..., u]` and rows `2..n` are `[s, v, ..., v]` with adjacent
decoy values `u = v + 1` chosen outside the collision window around `s`. -/
@[expose] def constructSingularGrid (b n m d s : ℕ) : List (List ℕ) :=
  let v := if s < b ^ d - m - 1 then b ^ d - 2 else b ^ d - 2 * m - 2
  let u := v + 1
  (s :: List.replicate (m - 1) u) :: List.replicate (n - 1) (s :: List.replicate (m - 1) v)

/-- Constructive deterministic MISSP encryption of a `d`-digit plaintext `s` under `(b, n, m, d)`.
-/
@[expose] def encryptPlaintext (b n m d s : ℕ) : List ℕ :=
  serializeGrid b d (constructSingularGrid b n m d s)

private theorem isNonemptySubsetSum_cons_replicate_iff {s w r t : ℕ} :
    IsNonemptySubsetSum (s :: List.replicate r w) t ↔
      (∃ k ≤ r, t = s + k * w) ∨ (∃ k, 1 ≤ k ∧ k ≤ r ∧ t = k * w) := by
  rw [isNonemptySubsetSum_iff_sublist]
  have hsub_rep : ∀ {B : List ℕ}, B.Sublist (List.replicate r w) ↔
      ∃ k ≤ r, B = List.replicate k w := by
    intro B
    constructor
    · intro hB
      refine ⟨B.length, hB.length_le.trans (by simp), ?_⟩
      apply List.eq_replicate_iff.mpr
      exact ⟨rfl, fun a ha ↦ (List.mem_replicate.mp (hB.subset ha)).2⟩
    · rintro ⟨k, hk, rfl⟩
      exact List.replicate_sublist_replicate w |>.mpr hk
  constructor
  · rintro ⟨B, hB, hne, rfl⟩
    cases hB with
    | cons _ hB' =>
      obtain ⟨k, hk, rfl⟩ := hsub_rep.mp hB'
      have hk1 : 1 ≤ k := by
        cases k with
        | zero => exact (hne rfl).elim
        | succ _ => omega
      exact Or.inr ⟨k, hk1, hk, by simp⟩
    | cons_cons _ hB' =>
      obtain ⟨k, hk, rfl⟩ := hsub_rep.mp hB'
      exact Or.inl ⟨k, hk, by simp⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk1, hk, rfl⟩)
    · refine ⟨s :: List.replicate k w, List.Sublist.cons_cons s (hsub_rep.mpr ⟨k, hk, rfl⟩),
        by simp, by simp⟩
    · refine ⟨List.replicate k w, List.Sublist.cons s (hsub_rep.mpr ⟨k, hk, rfl⟩), ?_, by simp⟩
      cases k with
      | zero => omega
      | succ _ => simp

/-- **Constructive Singular Grid Correctness**: for `n ≥ 2`, `1 ≤ m ≤ b ^ (d - 1)`,
`b ^ (d - 1) + 2 * m + 2 ≤ b ^ d`, `5 * m + 3 ≤ b ^ d`, and any `d`-digit plaintext
`s ∈ [b ^ (d - 1), b ^ d)`, `constructSingularGrid b n m d s` has `n` rows of length `m`, all
entries strictly `d`-digit, and satisfies `IsSingular` with unique plaintext `s`. -/
theorem isSingular_constructSingularGrid {b n m d s : ℕ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hmb : m ≤ b ^ (d - 1))
    (hbd_lo : b ^ (d - 1) + 2 * m + 2 ≤ b ^ d) (hbd : 5 * m + 3 ≤ b ^ d)
    (hs_lo : b ^ (d - 1) ≤ s) (hs_hi : s < b ^ d) :
    (constructSingularGrid b n m d s).length = n ∧
    (∀ row ∈ constructSingularGrid b n m d s, row.length = m) ∧
    (∀ row ∈ constructSingularGrid b n m d s, ∀ x ∈ row, b ^ (d - 1) ≤ x ∧ x < b ^ d) ∧
    IsSingular ⟨constructSingularGrid b n m d s⟩ s := by
  set v := if s < b ^ d - m - 1 then b ^ d - 2 else b ^ d - 2 * m - 2
  set u := v + 1
  have hv_lo : b ^ (d - 1) ≤ v := by
    dsimp only [v]
    split_ifs <;> omega
  have hu_hi : u < b ^ d := by
    dsimp only [u, v]
    split_ifs <;> omega
  have hv_large : b ^ d ≤ 2 * v + 1 := by
    dsimp only [v]
    split_ifs <;> omega
  have h2v_m : b ^ d ≤ 2 * v - (m - 1) := by
    dsimp only [v]
    split_ifs <;> omega
  have hs_ne_v : ∀ k ≤ m - 1, s ≠ v - k := by
    intro k hk
    dsimp only [v]
    split_ifs with hlt <;> omega
  have hs_ne_v_add : ∀ k, 1 ≤ k → k ≤ m - 1 → s ≠ v + k := by
    intro k hk1 hk
    dsimp only [v]
    split_ifs with hlt <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [constructSingularGrid, List.length_cons, List.length_replicate]
    omega
  · intro row hrow
    simp only [constructSingularGrid, List.mem_cons, List.mem_replicate] at hrow
    rcases hrow with rfl | ⟨-, rfl⟩ <;> simp <;> omega
  · intro row hrow x hx
    simp only [constructSingularGrid, List.mem_cons, List.mem_replicate] at hrow
    rcases hrow with rfl | ⟨-, rfl⟩
    · simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨-, rfl⟩
      · exact ⟨hs_lo, hs_hi⟩
      · exact ⟨by omega, hu_hi⟩
    · simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨-, rfl⟩
      · exact ⟨hs_lo, hs_hi⟩
      · exact ⟨hv_lo, by omega⟩
  · rw [isSingular_iff]
    refine ⟨isCommonSubsetSum_iff.mpr ⟨by simp [constructSingularGrid], ?_⟩, ?_⟩
    · intro row hrow
      simp only [constructSingularGrid, List.mem_cons, List.mem_replicate] at hrow
      rcases hrow with rfl | ⟨-, rfl⟩ <;> exact isNonemptySubsetSum_of_mem (by simp)
    · intro t ht
      have hrow1 : IsNonemptySubsetSum (s :: List.replicate (m - 1) u) t :=
        (isCommonSubsetSum_iff.mp ht).2 _ (by simp [constructSingularGrid, u, v])
      have hrow2 : IsNonemptySubsetSum (s :: List.replicate (m - 1) v) t := by
        refine (isCommonSubsetSum_iff.mp ht).2 _ ?_
        simp only [constructSingularGrid, List.mem_cons, List.mem_replicate]
        exact Or.inr ⟨by omega, rfl⟩
      rw [isNonemptySubsetSum_cons_replicate_iff] at hrow1 hrow2
      have hku_lv : ∀ k l : ℕ, k ≤ m - 1 → l ≤ m - 1 → k * u = l * v → k = 0 ∧ l = 0 := by
        intro k l hk hl heq
        have hku : k * u = k * v + k := by dsimp only [u]; ring
        rw [hku] at heq
        by_cases hkl : l ≤ k
        · have hkv : l * v ≤ k * v := Nat.mul_le_mul_right v hkl
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [zero_mul, add_zero] at heq
          have : l = 0 := by
            rcases Nat.mul_eq_zero.mp heq.symm with h | h
            · exact h
            · omega
          exact ⟨rfl, this⟩
        · have hdiff : 1 ≤ l - k := by omega
          have hmul : 1 * v ≤ (l - k) * v := Nat.mul_le_mul_right v hdiff
          have hsub : (l - k) * v = k := by
            have : (l - k) * v + k * v = l * v := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            omega
          omega
      rcases hrow1 with ⟨k, hk, rfl⟩ | ⟨k, hk1, hk, rfl⟩
      · rcases hrow2 with ⟨l, hl, heq⟩ | ⟨l, hl1, hl, heq⟩
        · have hkl : k * u = l * v := by omega
          have ⟨hk0, _⟩ := hku_lv k l hk hl hkl
          subst hk0
          simp
        · -- `s + k * (v + 1) = l * v`
          have hku : k * u = k * v + k := by dsimp only [u]; ring
          rw [hku] at heq
          by_cases hlk : l ≤ k
          · have : l * v ≤ k * v := Nat.mul_le_mul_right v hlk
            omega
          · by_cases hlk1 : l = k + 1
            · subst hlk1
              have hmul : (k + 1) * v = k * v + v := by ring
              rw [hmul] at heq
              exact (hs_ne_v k hk (by omega)).elim
            · have h2 : 2 ≤ l - k := by omega
              have hmul : 2 * v ≤ (l - k) * v := Nat.mul_le_mul_right v h2
              have hsub : (l - k) * v + k * v = l * v := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              omega
      · rcases hrow2 with ⟨l, hl, heq⟩ | ⟨l, hl1, hl, heq⟩
        · -- `k * (v + 1) = s + l * v`
          have hku : k * u = k * v + k := by dsimp only [u]; ring
          rw [hku] at heq
          by_cases hkl : k ≤ l
          · have : k * v ≤ l * v := Nat.mul_le_mul_right v hkl
            omega
          · by_cases hkl1 : k = l + 1
            · subst hkl1
              have hmul : (l + 1) * v = l * v + v := by ring
              rw [hmul] at heq
              exact (hs_ne_v_add (l + 1) hk1 hk (by omega)).elim
            · have h2 : 2 ≤ k - l := by omega
              have hmul : 2 * v ≤ (k - l) * v := Nat.mul_le_mul_right v h2
              have hsub : (k - l) * v + l * v = k * v := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              omega
        · have ⟨hk0, _⟩ := hku_lv k l hk hl heq
          omega

/-- **Constructive Encryption-Decryption Round-Trip**: encrypting any `d`-digit plaintext `s` with
`encryptPlaintext b n m d s` and decrypting with `(m, d)` recovers `some s`. -/
theorem decryptCiphertext_encryptPlaintext {b n m d s : ℕ}
    (hb : 2 ≤ b) (hn : 2 ≤ n) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hmb : m ≤ b ^ (d - 1)) (hbd_lo : b ^ (d - 1) + 2 * m + 2 ≤ b ^ d)
    (hbd : 5 * m + 3 ≤ b ^ d)
    (hs_lo : b ^ (d - 1) ≤ s) (hs_hi : s < b ^ d) :
    decryptCiphertext b m d (encryptPlaintext b n m d s) = some s := by
  have ⟨hgrid_len, hrows, hbounds, hsing⟩ :=
    isSingular_constructSingularGrid hn hm hmb hbd_lo hbd hs_lo hs_hi
  let key : MISSPKey := ⟨n, m, d, by omega, by omega, by omega⟩
  exact decryptCiphertext_serializeGrid (by omega) key hgrid_len hrows
    (fun row hrow x hx ↦ (hbounds row hrow x hx).2) hsing

/-! ### `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` Instantiation -/

/-- Valid MISSP symmetric key satisfying the constructive singular encryption bounds for base `b`
and digit width `d`. -/
@[ext]
structure ValidMISSPKey (b d : ℕ) where
  /-- Number of sets `n ≥ 2`. -/
  numSets : ℕ
  /-- Set size `m ≥ 1`. -/
  setSize : ℕ
  /-- At least two sets. -/
  numSets_ge : 2 ≤ numSets
  /-- Positive set size. -/
  setSize_pos : 1 ≤ setSize
  /-- Set size fits below `b ^ (d - 1)`. -/
  setSize_le : setSize ≤ b ^ (d - 1)
  /-- Upper `d`-digit range separates decoys from `b ^ (d - 1)`. -/
  digitGap_ge : b ^ (d - 1) + 2 * setSize + 2 ≤ b ^ d
  /-- Digit space accommodates non-colliding decoys (`5 * m + 3 ≤ b ^ d`). -/
  digitSpace_ge : 5 * setSize + 3 ≤ b ^ d
  deriving DecidableEq

/-- Plaintext domain of `d`-digit base-`b` integers `[b ^ (d - 1), b ^ d)`. -/
abbrev DigitPlaintext (b d : ℕ) := {s : ℕ // b ^ (d - 1) ≤ s ∧ s < b ^ d}

/-- Concrete instantiation of `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` for the MISSP
encryption scheme over `d`-digit plaintexts and valid keys. -/
noncomputable def misspEncScheme (b d : ℕ) (hb : 2 ≤ b) (hd : 1 ≤ d)
    (gen : PMF (ValidMISSPKey b d)) :
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme (DigitPlaintext b d) (ValidMISSPKey b d)
      (List ℕ) :=
  Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ofPure gen
    (fun k msg ↦ encryptPlaintext b k.numSets k.setSize d msg.val)
    (fun k C ↦
      match decryptCiphertext b k.setSize d C with
      | some s =>
        if h : b ^ (d - 1) ≤ s ∧ s < b ^ d then ⟨s, h⟩
        else ⟨b ^ (d - 1), le_rfl, Nat.pow_lt_pow_right (by omega) (by omega)⟩
      | none => ⟨b ^ (d - 1), le_rfl, Nat.pow_lt_pow_right (by omega) (by omega)⟩)
    (fun k msg ↦ by
      have hdec := decryptCiphertext_encryptPlaintext hb k.numSets_ge k.setSize_pos hd
        k.setSize_le k.digitGap_ge k.digitSpace_ge msg.property.1 msg.property.2
      simp [hdec, msg.property])

/-! ### Dictionary Communication Protocol (§4, Fig. 4) -/

/-- A dictionary entry pairing a plaintext sign with its numeric code number (§4, Fig. 4:
`Sign Class`). -/
@[ext]
structure Sign (α : Type*) where
  /-- The original symbol. -/
  original : α
  /-- Its numeric code in the dictionary. -/
  codeNumber : ℕ
  deriving DecidableEq, Repr

/-- A bijective dictionary mapping symbols of type `α` to distinct numeric codes (§4, Fig. 4:
`Dictionary Class`). -/
@[ext]
structure Dictionary (α : Type*) where
  /-- List of sign-code entries. -/
  entries : List (Sign α)
  /-- Symbols appear without duplicates. -/
  nodup_original : (entries.map Sign.original).Nodup
  /-- Code numbers appear without duplicates. -/
  nodup_code : (entries.map Sign.codeNumber).Nodup

/-- Look up the code number of a symbol `a` in dictionary `dict`. -/
@[expose] def Dictionary.encodeSign {α : Type*} [DecidableEq α] (dict : Dictionary α) (a : α) :
    Option ℕ :=
  (dict.entries.find? fun s ↦ decide (s.original = a)).map Sign.codeNumber

/-- Look up the original symbol for a code number `c` in dictionary `dict`. -/
@[expose] def Dictionary.decodeSign {α : Type*} (dict : Dictionary α) (c : ℕ) : Option α :=
  (dict.entries.find? fun s ↦ decide (s.codeNumber = c)).map Sign.original

private theorem find?_eq_some_of_mem_nodup {α β : Type*} [DecidableEq β] {l : List α}
    (f : α → β) (hnd : (l.map f).Nodup) {x : α} (hx : x ∈ l) :
    l.find? (fun y ↦ decide (f y = f x)) = some x := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?]
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp
    · have hne : f a ≠ f x := fun heq ↦ hnd.1 (List.mem_map.mpr ⟨x, hmem, heq.symm⟩)
      simp only [decide_eq_false hne]
      exact ih hnd.2 hmem

/-- Decoding the dictionary code of any encoded symbol recovers the original symbol (§4). -/
theorem Dictionary.decodeSign_encodeSign {α : Type*} [DecidableEq α] (dict : Dictionary α)
    {a : α} {c : ℕ} (h : dict.encodeSign a = some c) :
    dict.decodeSign c = some a := by
  unfold Dictionary.encodeSign at h
  cases hf : dict.entries.find? (fun s ↦ decide (s.original = a)) with
  | none => simp [hf] at h
  | some s =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    subst h
    have hs_mem : s ∈ dict.entries := List.mem_of_find?_eq_some hf
    have hs_orig : s.original = a :=
      of_decide_eq_true (List.find?_some (p := fun t : Sign α ↦ decide (t.original = a)) hf)
    unfold Dictionary.decodeSign
    rw [find?_eq_some_of_mem_nodup Sign.codeNumber dict.nodup_code hs_mem]
    simp [hs_orig]

/-- Encrypt a message (list of symbols) using dictionary `dict` and MISSP key `(b, n, m, d)` (§4:
`Encryption Class`). -/
@[expose] def encryptMessage {α : Type*} [DecidableEq α] (dict : Dictionary α)
    (b n m d : ℕ) (msg : List α) : Option (List (List ℕ)) :=
  msg.mapM fun a ↦ (dict.encodeSign a).map (encryptPlaintext b n m d)

/-- Decrypt a list of ciphertexts back into a message using dictionary `dict` and key `(b, m, d)`
(§4: `Decryption Class`). -/
@[expose] def decryptMessage {α : Type*} (dict : Dictionary α) (b m d : ℕ)
    (cts : List (List ℕ)) : Option (List α) :=
  cts.mapM fun C ↦ (decryptCiphertext b m d C).bind dict.decodeSign

/-- **Communication Protocol Round-Trip Correctness** (`arXiv:2401.09221`, §4): if every code in
dictionary `dict` is a valid `d`-digit base-`b` integer and `k` is a valid MISSP key, then
decrypting any encrypted message recovers the exact original message. -/
theorem decryptMessage_encryptMessage {α : Type*} [DecidableEq α] (dict : Dictionary α)
    {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (k : ValidMISSPKey b d)
    (hcodes : ∀ s ∈ dict.entries, b ^ (d - 1) ≤ s.codeNumber ∧ s.codeNumber < b ^ d)
    {msg : List α} {cts : List (List ℕ)}
    (henc : encryptMessage dict b k.numSets k.setSize d msg = some cts) :
    decryptMessage dict b k.setSize d cts = some msg := by
  induction msg generalizing cts with
  | nil =>
    simp only [encryptMessage, List.mapM_nil, pure, Option.some.injEq] at henc
    subst henc
    rfl
  | cons a rest ih =>
    simp only [encryptMessage, List.mapM_cons, bind, Option.bind_eq_some_iff] at henc
    rcases henc with ⟨C, hC, restCts, hrest, hcons⟩
    simp only [pure, Option.some.injEq] at hcons
    subst hcons
    simp only [Option.map_eq_some_iff] at hC
    rcases hC with ⟨c, hc_enc, rfl⟩
    have hc_bounds : b ^ (d - 1) ≤ c ∧ c < b ^ d := by
      unfold Dictionary.encodeSign at hc_enc
      cases hf : dict.entries.find? (fun s ↦ decide (s.original = a)) with
      | none => simp [hf] at hc_enc
      | some s =>
        simp only [hf, Option.map_some, Option.some.injEq] at hc_enc
        subst hc_enc
        exact hcodes s (List.mem_of_find?_eq_some hf)
    have hdec_C : decryptCiphertext b k.setSize d (encryptPlaintext b k.numSets k.setSize d c) =
        some c :=
      decryptCiphertext_encryptPlaintext hb k.numSets_ge k.setSize_pos hd k.setSize_le
        k.digitGap_ge k.digitSpace_ge hc_bounds.1 hc_bounds.2
    have hdec_sign : dict.decodeSign c = some a := dict.decodeSign_encodeSign hc_enc
    have hdec_rest : decryptMessage dict b k.setSize d restCts = some rest := ih hrest
    simp only [decryptMessage, List.mapM_cons, bind, hdec_C, Option.bind_some, hdec_sign]
    change Option.bind (decryptMessage dict b k.setSize d restCts) (fun t ↦ some (a :: t)) =
      some (a :: rest)
    rw [hdec_rest]
    rfl

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate witness for `ValidMISSPKey 10 2` matching the Fig. 1 dimensions (`n = 4, m = 4,
d = 2`). -/
theorem exists_validMISSPKey_fig1_dims :
    ∃ k : ValidMISSPKey 10 2, k.numSets = 4 ∧ k.setSize = 4 :=
  ⟨⟨4, 4, by omega, by omega, by decide, by decide, by decide⟩, rfl, rfl⟩

/-- Non-degenerate witness for the §4 dictionary protocol: a 3-symbol ASCII dictionary (`'A' ↦ 65`,
`'B' ↦ 66`, `'C' ↦ 67`) whose encryption and decryption invert identically under the `(4, 4, 2)`
key. -/
theorem exists_nontrivial_dictionary_roundtrip :
    ∃ (dict : Dictionary Char) (k : ValidMISSPKey 10 2) (cts : List (List ℕ)),
      dict.entries.length = 3 ∧
      encryptMessage dict 10 k.numSets k.setSize 2 ['A', 'B', 'C'] = some cts ∧
      decryptMessage dict 10 k.setSize 2 cts = some ['A', 'B', 'C'] := by
  let dict : Dictionary Char :=
    ⟨[⟨'A', 65⟩, ⟨'B', 66⟩, ⟨'C', 67⟩], by decide, by decide⟩
  let k : ValidMISSPKey 10 2 := ⟨4, 4, by omega, by omega, by decide, by decide, by decide⟩
  let cts : List (List ℕ) :=
    [encryptPlaintext 10 4 4 2 65, encryptPlaintext 10 4 4 2 66, encryptPlaintext 10 4 4 2 67]
  have henc : encryptMessage dict 10 k.numSets k.setSize 2 ['A', 'B', 'C'] = some cts := rfl
  refine ⟨dict, k, cts, rfl, henc, ?_⟩
  exact decryptMessage_encryptMessage dict (by omega) (by omega) k
    (fun s hs ↦ by
      simp only [dict, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
    henc

end Papers.arxiv_2401_09221
