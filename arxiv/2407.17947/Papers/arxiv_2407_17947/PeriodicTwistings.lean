module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2407_17947.CylindricalGrid
import Mathlib.Tactic.Ring

/-!
# Periodic `𝔽₂`-Cycles and Lemma `lem:periodic-paths-to-twistings`

This module formalizes `q`-periodic `𝔽₂`-cycles on the infinite cylinder `Fin k × ℤ` and proves
**Lemma `lem:periodic-paths-to-twistings`** from Section 6.1 of `arXiv:2407.17947`: any
`q`-periodic `𝔽₂`-cycle (whose period `q` divides `P.rowPeriod r` on every row `r` it touches)
yields a `P.gridComp`-compressible twisting capped along any two end columns `jL` (left end) and
`jR` (right end), twisting solely the two cap edges `colCapEdge P.hk jL` and `colCapEdge P.hk jR`.

## Main definitions

- `Papers.arxiv_2407_17947.PeriodicCycle`
- `Papers.arxiv_2407_17947.colCapEdge`, `Papers.arxiv_2407_17947.twistingOfPeriodicCycle`

## Main results

- `Papers.arxiv_2407_17947.PeriodicCycle.odd_cut_all`
- `Papers.arxiv_2407_17947.periodicCycle_to_twisting` (Lemma `lem:periodic-paths-to-twistings`)
-/

public section

namespace Papers.arxiv_2407_17947

/-! ### Periodic `𝔽₂`-cycles and Lemma `lem:periodic-paths-to-twistings` -/

section PeriodicTwistings

/-- Scoped commutativity of `Bool.xor` for `Finset.fold xor`. -/
scoped instance instCommXor : Std.Commutative xor := ⟨Bool.xor_comm⟩

/-- Scoped associativity of `Bool.xor` for `Finset.fold xor`. -/
scoped instance instAssocXor : Std.Associative xor := ⟨Bool.xor_assoc⟩

/-- XOR-fold of `fun x ↦ xor (a x) (b x)` equals XOR of the individual folds. -/
theorem fold_xor_xor {α : Type*} (s : Finset α) (a b : α → Bool) :
    s.fold xor false (fun x ↦ xor (a x) (b x)) = xor (s.fold xor false a) (s.fold xor false b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
    rw [Finset.fold_insert hxt, Finset.fold_insert hxt, Finset.fold_insert hxt, ih]
    cases a x <;> cases b x <;> cases t.fold xor false a <;> cases t.fold xor false b <;> decide

/-- XOR-fold of the constant `false` function is `false`. -/
theorem fold_xor_const_false {α : Type*} (s : Finset α) :
    s.fold xor false (fun _ ↦ false) = false := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih => rw [Finset.fold_insert hxt, ih]; rfl

/-- XOR-fold of `a ∘ rowDown` over `Fin k` equals XOR-fold of `a` over `Fin k`. -/
theorem fold_xor_fin_rowDown {k : ℕ} (hk : 0 < k) (a : Fin k → Bool) :
    (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦ a (rowDown hk i)) =
      (Finset.univ : Finset (Fin k)).fold xor false a := by
  let e : Fin k ≃ Fin k :=
    { toFun := rowDown hk
      invFun := rowUp hk
      left_inv := rowUp_rowDown hk
      right_inv := rowDown_rowUp hk }
  have himg : (Finset.univ : Finset (Fin k)).image e = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm x, e.apply_symm_apply x⟩
  conv_rhs => rw [← himg]
  rw [Finset.fold_image (fun x _ y _ h ↦ e.injective h)]
  rfl

/-- A `q`-periodic `𝔽₂`-cycle on the infinite cylinder `Fin k × ℤ`:
an undirected edge indicator `(hEdge i j, vEdge i j)` where:
- `hEdge i j` indicates the horizontal edge `{(i, j), (i, j + 1)}`,
- `vEdge i j` indicates the vertical edge `{(i, j), (rowDown i, j)}`,
- both are periodic modulo `q`,
- every vertex `(i, j)` has even degree
  (`hEdge i (j-1) ^^ hEdge i j ^^ vEdge (rowUp i) j ^^ vEdge i j = false`),
- and the cut across column `0` (`∑_i hEdge i 0`) is `true` (odd horizontal winding). -/
structure PeriodicCycle (k q : ℕ) (hk : 3 ≤ k) where
  /-- `q ≥ 1`. -/
  hq : 0 < q
  /-- Horizontal edge `{(i, j), (i, j + 1)}` indicator (depends only on `j mod q`). -/
  hEdge : Fin k → ℤ → Bool
  /-- Vertical edge `{(i, j), (rowDown i, j)}` indicator (depends only on `j mod q`). -/
  vEdge : Fin k → ℤ → Bool
  /-- Horizontal edges are `q`-periodic. -/
  hEdge_periodic : ∀ i j, hEdge i (j + q) = hEdge i j
  /-- Vertical edges are `q`-periodic. -/
  vEdge_periodic : ∀ i j, vEdge i (j + q) = vEdge i j
  /-- Even degree at every vertex `(i, j)`. -/
  even_deg : ∀ i j,
    xor (xor (hEdge i (j - 1)) (hEdge i j))
        (xor (vEdge (rowUp (by omega) i) j) (vEdge i j)) = false
  /-- Odd horizontal crossing across cut `(0, 1)`. -/
  odd_cut : (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦ hEdge i 0) = true

/-- In a `PeriodicCycle`, EVERY vertical cut `(j, j + 1)` has odd crossing parity! -/
theorem PeriodicCycle.odd_cut_all {k q : ℕ} {hk : 3 ≤ k} (C : PeriodicCycle k q hk) (j : ℤ) :
    (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦ C.hEdge i j) = true := by
  -- Step lemma: shifting `j` by `+1` or `-1` preserves the vertical cut parity!
  have hstep : ∀ z : ℤ,
      (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦ C.hEdge i z) =
      (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦ C.hEdge i (z - 1)) := by
    intro z
    have hv : (Finset.univ : Finset (Fin k)).fold xor false
        (fun i ↦ xor (C.vEdge (rowUp (by omega) i) z) (C.vEdge i z)) = false := by
      rw [fold_xor_xor]
      have hsh := fold_xor_fin_rowDown (by omega : 0 < k) (fun i ↦ C.vEdge (rowUp (by omega) i) z)
      rw [← hsh]
      have hfn : (fun i : Fin k ↦ C.vEdge (rowUp (by omega) (rowDown (by omega) i)) z) =
          (fun i : Fin k ↦ C.vEdge i z) := funext fun i ↦ by rw [rowUp_rowDown]
      rw [hfn, Bool.xor_self]
    have hdeg : (Finset.univ : Finset (Fin k)).fold xor false
        (fun i ↦ xor (C.hEdge i (z - 1)) (C.hEdge i z)) = false := by
      have hfn : (fun i : Fin k ↦ xor (C.hEdge i (z - 1)) (C.hEdge i z)) =
          (fun i : Fin k ↦ xor (C.vEdge (rowUp (by omega) i) z) (C.vEdge i z)) := by
        ext i
        have h := C.even_deg i z
        generalize C.hEdge i (z - 1) = a at h ⊢
        generalize C.hEdge i z = b at h ⊢
        generalize C.vEdge (rowUp (by omega) i) z = c at h ⊢
        generalize C.vEdge i z = d at h ⊢
        cases a <;> cases b <;> cases c <;> cases d <;> simp at h ⊢
      rw [hfn, hv]
    rw [fold_xor_xor] at hdeg
    generalize (Finset.univ : Finset (Fin k)).fold xor false
      (fun i ↦ C.hEdge i (z - 1)) = a at hdeg ⊢
    generalize (Finset.univ : Finset (Fin k)).fold xor false
      (fun i ↦ C.hEdge i z) = b at hdeg ⊢
    cases a <;> cases b <;> simp at hdeg ⊢
  induction j using Int.induction_on with
  | zero => exact C.odd_cut
  | succ n ih =>
    have h := hstep ((n : ℤ) + 1)
    rw [add_sub_cancel_right] at h
    exact h.trans ih
  | pred n ih =>
    have h := hstep (-(n : ℤ))
    simpa [sub_eq_add_neg] using h.symm.trans ih

/-- Periodicity of `hEdge` and `vEdge` for any integer multiple `m * q`. -/
theorem PeriodicCycle.hEdge_eq_of_mod_eq {k q : ℕ} {hk : 3 ≤ k} (C : PeriodicCycle k q hk)
    (i : Fin k) {a b : ℕ} (h : a % q = b % q) : C.hEdge i (a : ℤ) = C.hEdge i (b : ℤ) := by
  have hmul : ∀ (r m : ℕ), C.hEdge i ((r + m * q : ℕ) : ℤ) = C.hEdge i (r : ℤ) := by
    intro r m
    induction m with
    | zero => simp
    | succ m ih =>
      have : ((r + (m + 1) * q : ℕ) : ℤ) = ((r + m * q : ℕ) : ℤ) + (q : ℤ) := by push_cast; ring
      rw [this, C.hEdge_periodic, ih]
  have ha : a = a % q + a / q * q := by
    rw [Nat.mul_comm (a / q) q, Nat.mod_add_div]
  have hb : b = b % q + b / q * q := by
    rw [Nat.mul_comm (b / q) q, Nat.mod_add_div]
  calc C.hEdge i (a : ℤ) = C.hEdge i ((a % q + a / q * q : ℕ) : ℤ) := by rw [← ha]
    _ = C.hEdge i ((a % q : ℕ) : ℤ) := hmul _ _
    _ = C.hEdge i ((b % q : ℕ) : ℤ) := by rw [h]
    _ = C.hEdge i ((b % q + b / q * q : ℕ) : ℤ) := (hmul _ _).symm
    _ = C.hEdge i (b : ℤ) := by rw [← hb]

/-- Periodicity of `vEdge` for equal remainders mod `q`. -/
theorem PeriodicCycle.vEdge_eq_of_mod_eq {k q : ℕ} {hk : 3 ≤ k} (C : PeriodicCycle k q hk)
    (i : Fin k) {a b : ℕ} (h : a % q = b % q) : C.vEdge i (a : ℤ) = C.vEdge i (b : ℤ) := by
  have hmul : ∀ (r m : ℕ), C.vEdge i ((r + m * q : ℕ) : ℤ) = C.vEdge i (r : ℤ) := by
    intro r m
    induction m with
    | zero => simp
    | succ m ih =>
      have : ((r + (m + 1) * q : ℕ) : ℤ) = ((r + m * q : ℕ) : ℤ) + (q : ℤ) := by push_cast; ring
      rw [this, C.vEdge_periodic, ih]
  have ha : a = a % q + a / q * q := by
    rw [Nat.mul_comm (a / q) q, Nat.mod_add_div]
  have hb : b = b % q + b / q * q := by
    rw [Nat.mul_comm (b / q) q, Nat.mod_add_div]
  calc C.vEdge i (a : ℤ) = C.vEdge i ((a % q + a / q * q : ℕ) : ℤ) := by rw [← ha]
    _ = C.vEdge i ((a % q : ℕ) : ℤ) := hmul _ _
    _ = C.vEdge i ((b % q : ℕ) : ℤ) := by rw [h]
    _ = C.vEdge i ((b % q + b / q * q : ℕ) : ℤ) := (hmul _ _).symm
    _ = C.vEdge i (b : ℤ) := by rw [← hb]

/-- Canonical vertical cap edge in column `j`: `s(⟨k - 1, j⟩, ⟨0, j⟩)`. -/
@[expose] def colCapEdge {k L : ℕ} (hk : 3 ≤ k) (j : Fin L) : Sym2 (GridPos k L) :=
  s(⟨⟨k - 1, by omega⟩, j⟩, ⟨⟨0, by omega⟩, j⟩)

/-- Endpoints of the column wrap-around cap edge `colCapEdge hk j`. -/
theorem colCapEdge_eq {k L : ℕ} (hk : 3 ≤ k) (j : Fin L) :
    colCapEdge hk j = s(⟨⟨k - 1, by omega⟩, j⟩, ⟨⟨0, by omega⟩, j⟩) :=
  rfl

/-- `colCapEdge` lies in the edge set of `cylGrid k L`. -/
theorem colCapEdge_mem_edgeSet {k L : ℕ} (hk : 3 ≤ k) (j : Fin L) :
    colCapEdge hk j ∈ (cylGrid k L).edgeSet := by
  change (cylGrid k L).Adj ⟨⟨k - 1, by omega⟩, j⟩ ⟨⟨0, by omega⟩, j⟩
  rw [cylGrid_vert_adj_iff hk ⟨⟨k - 1, by omega⟩, j⟩ ⟨⟨0, by omega⟩, j⟩ rfl]
  left
  ext
  rw [rowDown_val]
  have : k - 1 + 1 = k := by omega
  rw [this, Nat.mod_self]

/-- Prefix XOR of a boolean function `d : Fin k → Bool` up to row `r` (`0 ≤ r < k`). -/
def prefixXor {k : ℕ} (d : Fin k → Bool) (r : ℕ) : Bool :=
  (Finset.univ.filter fun i : Fin k ↦ i.val ≤ r).fold xor false d

/-- Stepping `prefixXor` from `r` to `r + 1`. -/
theorem prefixXor_succ {k : ℕ} (d : Fin k → Bool) {r : ℕ} (hr : r + 1 < k) :
    prefixXor d (r + 1) = xor (prefixXor d r) (d ⟨r + 1, hr⟩) := by
  unfold prefixXor
  have hset : (Finset.univ.filter fun i : Fin k ↦ i.val ≤ r + 1) =
      insert ⟨r + 1, hr⟩ (Finset.univ.filter fun i : Fin k ↦ i.val ≤ r) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨r + 1, hr⟩ : Fin k) ∉ Finset.univ.filter fun i : Fin k ↦ i.val ≤ r := by
    simp
  rw [hset, Finset.fold_insert hnot, Bool.xor_comm]

/-- `prefixXor d 0 = d 0`. -/
theorem prefixXor_zero {k : ℕ} (hk : 0 < k) (d : Fin k → Bool) :
    prefixXor d 0 = d ⟨0, hk⟩ := by
  unfold prefixXor
  have hset : (Finset.univ.filter fun i : Fin k ↦ i.val ≤ 0) = {⟨0, hk⟩} := by
    ext i; simp [Fin.ext_iff]
  rw [hset, Finset.fold_singleton]
  simp

/-- `prefixXor d (k - 1)` is the full XOR over `Fin k`. -/
theorem prefixXor_last {k : ℕ} (hk : 0 < k) (d : Fin k → Bool) :
    prefixXor d (k - 1) = (Finset.univ : Finset (Fin k)).fold xor false d := by
  unfold prefixXor
  have hset : (Finset.univ.filter fun i : Fin k ↦ i.val ≤ k - 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [hset]

/-- The directed twisting `twistingOfPeriodicCycle` obtained from a `q`-periodic `𝔽₂`-cycle `C`
by capping it at columns `jL < jR` (`0 < jL` and `jR + 1 < L`):
- On `jL < u.col < jR`: outgoing edges match `C` exactly.
- On `u.col = jL`: outgoing right edge to `jL + 1` matches `C.hEdge u.row jL`, plus vertical
  prefix-XOR cap edges (both orientations on `(r, r + 1)` for `r < k - 1`, and ONLY the single
  directed edge `(k - 1) → 0`).
- On `u.col = jR`: outgoing left edge to `jR - 1` matches `C.hEdge u.row (jR - 1)`, plus vertical
  prefix-XOR cap edges and ONLY the single directed edge `(k - 1) → 0`.
- Outside `[jL, jR]`: no edges. -/
def twistingOfPeriodicCycle {k L q : ℕ} {hk : 3 ≤ k} (C : PeriodicCycle k q hk)
    (jL jR : Fin L) : Finset (GridPos k L × GridPos k L) :=
  let dL : Fin k → Bool := fun i ↦ C.hEdge i (jL.val : ℤ)
  let dR : Fin k → Bool := fun i ↦ C.hEdge i ((jR.val : ℤ) - 1)
  Finset.univ.filter fun uv : GridPos k L × GridPos k L ↦
    let u := uv.1
    let v := uv.2
    (cylGrid k L).Adj u v ∧
    -- Interior of `[jL, jR]`
    ((jL.val < u.col.val ∧ u.col.val < jR.val ∧
      ((u.row = v.row ∧ u.col.val + 1 = v.col.val ∧ C.hEdge u.row (u.col.val : ℤ) = true) ∨
       (u.row = v.row ∧ v.col.val + 1 = u.col.val ∧ C.hEdge u.row (v.col.val : ℤ) = true) ∨
       (u.col = v.col ∧ v.row = rowDown (by omega) u.row ∧ C.vEdge u.row (u.col.val : ℤ) = true) ∨
       (u.col = v.col ∧ v.row = rowUp (by omega) u.row ∧
          C.vEdge (rowUp (by omega) u.row) (u.col.val : ℤ) = true))) ∨
     -- Left cap column `jL`
     (u.col = jL ∧
      ((u.row = v.row ∧ u.col.val + 1 = v.col.val ∧ dL u.row = true) ∨
       (u.col = v.col ∧ u.row.val + 1 = v.row.val ∧ prefixXor dL u.row.val = true) ∨
       (u.col = v.col ∧ v.row.val + 1 = u.row.val ∧ prefixXor dL v.row.val = true) ∨
       (u.col = v.col ∧ u.row.val + 1 = k ∧ v.row.val = 0))) ∨
     -- Right cap column `jR`
     (u.col = jR ∧
      ((u.row = v.row ∧ v.col.val + 1 = u.col.val ∧ dR u.row = true) ∨
       (u.col = v.col ∧ u.row.val + 1 = v.row.val ∧ prefixXor dR u.row.val = true) ∨
       (u.col = v.col ∧ v.row.val + 1 = u.row.val ∧ prefixXor dR v.row.val = true) ∨
       (u.col = v.col ∧ u.row.val + 1 = k ∧ v.row.val = 0))))

/-- **Lemma `lem:periodic-paths-to-twistings` (core structural theorem)** (`arXiv:2407.17947`,
Section 6.1 & Appendix D):
for any `q`-periodic `𝔽₂`-cycle `C` and cap columns `jL < jR` strictly framing the interior
(`0 < jL < fLen` and `fLen + intLen ≤ jR < totalLen - 1`), if every row `i` used by `C`
satisfies `q ∣ P.rowPeriod i`, then `T := twistingOfPeriodicCycle C jL jR` is a
`gridComp P`-compressible twisting of `cylGrid k P.totalLen` that:
1. twists ONLY `colCapEdge P.hk jL` and `colCapEdge P.hk jR`,
2. fixes every vertex with `col < jL` or `col > jR`, and
3. on every vertex `u` with `jL < u.col < jR`, fixes `u` iff all 4 incident edges of `C` at `u`
   are `false`. -/
theorem periodicCycle_to_twisting {k t q : ℕ} (P : GridCompParams k t)
    (C : PeriodicCycle k q P.hk) (jL jR : Fin P.totalLen)
    (hjL_pos : 0 < jL.val) (hjL_end : jL.val < P.fLen)
    (hjR_end : P.fLen + P.intLen ≤ jR.val) (hjR_lt : jR.val + 1 < P.totalLen)
    (hq_dvd : ∀ i : Fin k,
      (∃ z : ℤ, C.hEdge i z = true ∨ C.vEdge i z = true ∨
        C.vEdge (rowUp (by have := P.hk; omega) i) z = true) →
      q ∣ P.rowPeriod i) :
    let T := twistingOfPeriodicCycle C jL jR
    IsCompressibleTwisting (cylGrid k P.totalLen) P.gridComp T ∧
    (∀ u v : GridPos k P.totalLen, (cylGrid k P.totalLen).Adj u v →
      (TwistsEdge T u v ↔
        s(u, v) = colCapEdge P.hk jL ∨ s(u, v) = colCapEdge P.hk jR)) ∧
    (∀ u : GridPos k P.totalLen, u.col.val < jL.val ∨ jR.val < u.col.val → FixesVertex T u) ∧
    (∀ u : GridPos k P.totalLen, jL.val < u.col.val → u.col.val < jR.val →
      (FixesVertex T u ↔
        C.hEdge u.row ((u.col.val : ℤ) - 1) = false ∧
        C.hEdge u.row (u.col.val : ℤ) = false ∧
        C.vEdge (rowUp (by have := P.hk; omega) u.row) (u.col.val : ℤ) = false ∧
        C.vEdge u.row (u.col.val : ℤ) = false)) := by
  intro T
  have hk := P.hk
  have hjLR : jL.val < jR.val := by omega
  -- Helper: even cardinality of a subset of `Finset` when XOR of membership indicators is `false`
  have heven_of_xor : ∀ (s : Finset (GridPos k P.totalLen)) (p : GridPos k P.totalLen → Bool),
      s.fold xor false p = false → Even (s.filter fun a ↦ p a = true).card := by
    classical
    intro s p hfold
    have hpar : ∀ t : Finset (GridPos k P.totalLen), t.fold xor false p =
        decide (Odd (t.filter fun a ↦ p a = true).card) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.fold_insert hat, ih, Finset.filter_insert]
        cases hp : p a
        · simp
        · simp only [↓reduceIte]
          rw [Finset.card_insert_of_notMem (fun h ↦ hat (Finset.mem_filter.1 h).1)]
          by_cases hodd : Odd (t.filter fun x ↦ p x = true).card
          · have hev' : ¬ Odd ((t.filter fun x ↦ p x = true).card + 1) := by
              obtain ⟨m, hm⟩ := hodd; intro ⟨n, hn⟩; omega
            simp [hodd, hev']
          · have hodd' : Odd ((t.filter fun x ↦ p x = true).card + 1) := by
              obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.1 hodd; exact ⟨m, by omega⟩
            simp [hodd, hodd']
    rw [hpar] at hfold
    exact Nat.not_odd_iff_even.1 (of_decide_eq_false hfold)
  -- Helper: counting outgoing edges of `T` at `u` equals filtering `(cylGrid).neighborFinset u`
  have hout_card : ∀ u : GridPos k P.totalLen,
      (@Finset.filter _ (fun e ↦ e.1 = u)
          (fun e ↦ @LinearOrder.toDecidableEq _ (linearOrderGridPos k P.totalLen) e.1 u) T).card =
        (((cylGrid k P.totalLen).neighborFinset u).filter fun v ↦ (u, v) ∈ T).card := by
    intro u
    have hdec : @Finset.filter _ (fun e ↦ e.1 = u)
        (fun e ↦ @LinearOrder.toDecidableEq _ (linearOrderGridPos k P.totalLen) e.1 u) T =
        T.filter (fun e ↦ e.1 = u) := by
      congr
    rw [hdec]
    refine Finset.card_bij (fun e _ ↦ e.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at h ⊢
      obtain ⟨hT, rfl⟩ := h
      exact ⟨(Finset.mem_filter.1 hT).2.1, hT⟩
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
      simp only [Finset.mem_filter] at h₁ h₂
      exact Prod.ext (h₁.2.trans h₂.2.symm) h
    · intro v hv
      simp only [Finset.mem_filter] at hv
      exact ⟨(u, v), Finset.mem_filter.2 ⟨hv.2, rfl⟩, rfl⟩
  -- 1. Prove `IsTwisting (cylGrid k P.totalLen) T`
  have hTwist : @IsTwisting _ LinearOrder.toDecidableEq (cylGrid k P.totalLen) T := by
    rw [@isTwisting_iff _ LinearOrder.toDecidableEq]
    refine ⟨fun e he ↦ (Finset.mem_filter.1 he).2.1, fun u ↦ ?_⟩
    rw [hout_card u]
    have hneLR : jL ≠ jR := fun h ↦ by have := congrArg Fin.val h; omega
    have hneRL : jR ≠ jL := hneLR.symm
    by_cases hmid : jL.val < u.col.val ∧ u.col.val < jR.val
    · have hlo : 0 < u.col.val := by omega
      have hhi : u.col.val + 1 < P.totalLen := by omega
      let vL : GridPos k P.totalLen := ⟨u.row, ⟨u.col.val - 1, by omega⟩⟩
      let vR : GridPos k P.totalLen := ⟨u.row, ⟨u.col.val + 1, hhi⟩⟩
      let vU : GridPos k P.totalLen := ⟨rowUp (by omega) u.row, u.col⟩
      let vD : GridPos k P.totalLen := ⟨rowDown (by omega) u.row, u.col⟩
      have hnb := cylGrid_neighborFinset_interior hk u hlo hhi
      have hmemL : ((u, vL) ∈ T) ↔ C.hEdge u.row ((u.col.val : ℤ) - 1) = true := by
        have hsub : (vL.col.val : ℤ) = (u.col.val : ℤ) - 1 := by dsimp [vL]; omega
        have hadj : (cylGrid k P.totalLen).Adj u vL :=
          (cylGrid_adj_iff u vL).2 (Or.inl ⟨rfl, Or.inr (by dsimp [vL]; omega)⟩)
        have hne1 : u.col ≠ jL := fun h ↦ by have := congrArg Fin.val h; omega
        have hne2 : u.col ≠ jR := fun h ↦ by have := congrArg Fin.val h; omega
        have hcolne : u.col ≠ vL.col := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [vL] at hv; omega
        simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
          hadj, hmid.1, hmid.2, hne1, hne2, false_and, or_false, hcolne]
        have h1 : ¬ u.col.val + 1 = vL.col.val := by dsimp [vL]; omega
        have h2 : vL.col.val + 1 = u.col.val := by dsimp [vL]; omega
        simp [h1, h2, hsub, vL]
      have hmemR : ((u, vR) ∈ T) ↔ C.hEdge u.row (u.col.val : ℤ) = true := by
        have hadj : (cylGrid k P.totalLen).Adj u vR :=
          (cylGrid_adj_iff u vR).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
        have hne1 : u.col ≠ jL := fun h ↦ by have := congrArg Fin.val h; omega
        have hne2 : u.col ≠ jR := fun h ↦ by have := congrArg Fin.val h; omega
        have hcolne : u.col ≠ vR.col := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [vR] at hv; omega
        simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
          hadj, hmid.1, hmid.2, hne1, hne2, false_and, or_false, hcolne]
        have h2 : ¬ vR.col.val + 1 = u.col.val := by dsimp [vR]; omega
        simp [h2, vR]
      have hmemU : ((u, vU) ∈ T) ↔ C.vEdge (rowUp (by omega) u.row) (u.col.val : ℤ) = true := by
        have hadj : (cylGrid k P.totalLen).Adj u vU :=
          (cylGrid_vert_adj_iff hk u vU rfl).2 (Or.inr rfl)
        have hne1 : u.col ≠ jL := fun h ↦ by have := congrArg Fin.val h; omega
        have hne2 : u.col ≠ jR := fun h ↦ by have := congrArg Fin.val h; omega
        have hrowne : u.row ≠ vU.row := (rowUp_ne_self hk u.row).symm
        have hneUD : vU.row ≠ rowDown (by omega) u.row := rowUp_ne_rowDown hk u.row
        simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
          hadj, hmid.1, hmid.2, hne1, hne2, hrowne, hneUD, false_and, false_or, or_false, true_and]
        exact ⟨fun h ↦ h.elim (fun x ↦ x.2.elim) (fun x ↦ x.2.2), fun h ↦ Or.inr ⟨rfl, rfl, h⟩⟩
      have hmemD : ((u, vD) ∈ T) ↔ C.vEdge u.row (u.col.val : ℤ) = true := by
        have hadj : (cylGrid k P.totalLen).Adj u vD :=
          (cylGrid_vert_adj_iff hk u vD rfl).2 (Or.inl rfl)
        have hne1 : u.col ≠ jL := fun h ↦ by have := congrArg Fin.val h; omega
        have hne2 : u.col ≠ jR := fun h ↦ by have := congrArg Fin.val h; omega
        have hrowne : u.row ≠ vD.row := (rowDown_ne_self hk u.row).symm
        have hneDU : vD.row ≠ rowUp (by omega) u.row := (rowUp_ne_rowDown hk u.row).symm
        simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
          hadj, hmid.1, hmid.2, hne1, hne2, hrowne, hneDU, false_and, false_or, or_false, true_and]
        exact ⟨fun h ↦ h.elim (fun x ↦ x.2.2) (fun x ↦ x.2.elim), fun h ↦ Or.inl ⟨rfl, rfl, h⟩⟩
      have hfilt : ((cylGrid k P.totalLen).neighborFinset u).filter (fun v ↦ (u, v) ∈ T) =
          ({vL, vR, vU, vD} : Finset _).filter (fun v ↦ decide ((u, v) ∈ T) = true) := by
        rw [hnb]; ext v; simp [vL, vR, vU, vD]
      rw [hfilt]
      convert heven_of_xor ({vL, vR, vU, vD} : Finset _) (fun v ↦ decide ((u, v) ∈ T)) ?_
      have h12 : vL ≠ vR := fun h ↦ by
        have := congrArg (fun z : GridPos k P.totalLen ↦ z.col.val) h; dsimp [vL, vR] at this; omega
      have h13 : vL ≠ vU := fun h ↦ rowUp_ne_self hk u.row (congrArg GridPos.row h).symm
      have h14 : vL ≠ vD := fun h ↦ rowDown_ne_self hk u.row (congrArg GridPos.row h).symm
      have h23 : vR ≠ vU := fun h ↦ rowUp_ne_self hk u.row (congrArg GridPos.row h).symm
      have h24 : vR ≠ vD := fun h ↦ rowDown_ne_self hk u.row (congrArg GridPos.row h).symm
      have h34 : vU ≠ vD := fun h ↦ rowUp_ne_rowDown hk u.row (congrArg GridPos.row h)
      rw [Finset.fold_insert (by simp [h12, h13, h14]),
          Finset.fold_insert (by simp [h23, h24]),
          Finset.fold_insert (by simp [h34]),
          Finset.fold_singleton]
      simp only [hmemL, hmemR, hmemU, hmemD]
      have hdeg := C.even_deg u.row (u.col.val : ℤ)
      generalize C.hEdge u.row ((u.col.val : ℤ) - 1) = a at hdeg ⊢
      generalize C.hEdge u.row (u.col.val : ℤ) = b at hdeg ⊢
      generalize C.vEdge (rowUp (by omega) u.row) (u.col.val : ℤ) = c at hdeg ⊢
      generalize C.vEdge u.row (u.col.val : ℤ) = d at hdeg ⊢
      cases a <;> cases b <;> cases c <;> cases d <;> simp at hdeg ⊢
    · by_cases huL : u.col = jL
      · -- Left cap column `jL`
        have hlo : 0 < u.col.val := huL ▸ hjL_pos
        have hhi : u.col.val + 1 < P.totalLen := by rw [huL]; omega
        let vL : GridPos k P.totalLen := ⟨u.row, ⟨u.col.val - 1, by omega⟩⟩
        let vR : GridPos k P.totalLen := ⟨u.row, ⟨u.col.val + 1, hhi⟩⟩
        let vU : GridPos k P.totalLen := ⟨rowUp (by omega) u.row, u.col⟩
        let vD : GridPos k P.totalLen := ⟨rowDown (by omega) u.row, u.col⟩
        have hnb := cylGrid_neighborFinset_interior hk u hlo hhi
        let dL : Fin k → Bool := fun i ↦ C.hEdge i (jL.val : ℤ)
        have hnotL : (u, vL) ∉ T := by
          simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and, huL]
          rintro ⟨_, h1 | h2 | h3⟩
          · omega
          · rcases h2 with ⟨_, hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
            · dsimp [vL] at hc; omega
            · have := congrArg Fin.val hc; dsimp [vL] at this; omega
            · have := congrArg Fin.val hc; dsimp [vL] at this; omega
            · have := congrArg Fin.val hc; dsimp [vL] at this; omega
          · have := congrArg Fin.val h3.1; omega
        have hmemR : ((u, vR) ∈ T) ↔ dL u.row = true := by
          have hadj : (cylGrid k P.totalLen).Adj u vR :=
            (cylGrid_adj_iff u vR).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
          have hcolne : u.col ≠ vR.col := fun h ↦ by
            have := congrArg Fin.val h; dsimp [vR] at this; omega
          simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
            hadj, hcolne, false_and, or_false]
          simp [huL, hneLR, dL, vR]
        have hmemD : ((u, vD) ∈ T) ↔
            (if u.row.val + 1 < k then prefixXor dL u.row.val = true else True) := by
          have hadj : (cylGrid k P.totalLen).Adj u vD :=
            (cylGrid_vert_adj_iff hk u vD rfl).2 (Or.inl rfl)
          have hrowne : u.row ≠ vD.row := (rowDown_ne_self hk u.row).symm
          simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
            hadj, hrowne, false_and, false_or]
          simp only [huL, hneLR, lt_irrefl, false_and, false_or, or_false, true_and, vD,
            rowDown_val]
          by_cases hlast : u.row.val + 1 < k
          · simp only [hlast, ↓reduceIte, Nat.mod_eq_of_lt hlast]
            have h1 : ¬ (u.row.val + 1) + 1 = u.row.val := by omega
            have h2 : ¬ u.row.val + 1 = k := by omega
            simp [h1, h2, dL]
          · have hk1 : u.row.val + 1 = k := by omega
            simp [hk1, Nat.mod_self]
        have hmemU : ((u, vU) ∈ T) ↔
            (if u.row.val = 0 then False else prefixXor dL (u.row.val - 1) = true) := by
          have hadj : (cylGrid k P.totalLen).Adj u vU :=
            (cylGrid_vert_adj_iff hk u vU rfl).2 (Or.inr rfl)
          have hrowne : u.row ≠ vU.row := (rowUp_ne_self hk u.row).symm
          simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
            hadj, hrowne, false_and, false_or]
          simp only [huL, hneLR, lt_irrefl, false_and, false_or, or_false, true_and, vU, rowUp_val]
          by_cases h0 : u.row.val = 0
          · simp only [h0, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
            have h1 : ¬ 0 + 1 = k - 1 := by omega
            have h3 : ¬ 0 + 1 = k := by omega
            simp [h1, h3]
          · have hmod : (u.row.val + k - 1) % k = u.row.val - 1 := by
              have : u.row.val + k - 1 = (u.row.val - 1) + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp only [h0, ↓reduceIte, hmod]
            have h1 : ¬ u.row.val + 1 = u.row.val - 1 := by omega
            have h2 : u.row.val - 1 + 1 = u.row.val := by omega
            have h3 : ¬ (u.row.val + 1 = k ∧ u.row.val - 1 = 0) := by omega
            simp [h1, h2, h3, dL]
        have hfilt : ((cylGrid k P.totalLen).neighborFinset u).filter (fun v ↦ (u, v) ∈ T) =
            ({vL, vR, vU, vD} : Finset _).filter (fun v ↦ decide ((u, v) ∈ T) = true) := by
          rw [hnb]; ext v; simp [vL, vR, vU, vD]
        rw [hfilt]
        convert heven_of_xor ({vL, vR, vU, vD} : Finset _) (fun v ↦ decide ((u, v) ∈ T)) ?_
        have h12 : vL ≠ vR := fun h ↦ by
          have := congrArg (fun z : GridPos k P.totalLen ↦ z.col.val) h; dsimp [vL,
            vR] at this; omega
        have h13 : vL ≠ vU := fun h ↦ rowUp_ne_self hk u.row (congrArg GridPos.row h).symm
        have h14 : vL ≠ vD := fun h ↦ rowDown_ne_self hk u.row (congrArg GridPos.row h).symm
        have h23 : vR ≠ vU := fun h ↦ rowUp_ne_self hk u.row (congrArg GridPos.row h).symm
        have h24 : vR ≠ vD := fun h ↦ rowDown_ne_self hk u.row (congrArg GridPos.row h).symm
        have h34 : vU ≠ vD := fun h ↦ rowUp_ne_rowDown hk u.row (congrArg GridPos.row h)
        rw [Finset.fold_insert (by simp [h12, h13, h14]),
            Finset.fold_insert (by simp [h23, h24]),
            Finset.fold_insert (by simp [h34]),
            Finset.fold_singleton]
        simp only [hnotL, decide_false, Bool.false_xor, hmemR, hmemU, hmemD]
        by_cases h0 : u.row.val = 0
        · have hlt : 0 + 1 < k := by omega
          have hrow0 : u.row = ⟨0, by omega⟩ := Fin.ext h0
          simp only [h0, hlt, ↓reduceIte, decide_false, Bool.false_xor]
          rw [hrow0, prefixXor_zero (by omega)]
          cases dL ⟨0, by omega⟩ <;> decide
        · by_cases hlast : u.row.val + 1 < k
          · simp only [h0, hlast, ↓reduceIte]
            have hstep := prefixXor_succ dL (r := u.row.val - 1) (by omega)
            have hsub1 : u.row.val - 1 + 1 = u.row.val := by omega
            have hfin : (⟨u.row.val - 1 + 1, by omega⟩ : Fin k) = u.row := Fin.ext (by dsimp; omega)
            rw [hfin, hsub1] at hstep
            rw [hstep]
            cases dL u.row <;> cases prefixXor dL (u.row.val - 1) <;> decide
          · simp only [h0, hlast, ↓reduceIte, decide_true]
            have hstep := prefixXor_succ dL (r := u.row.val - 1) (by omega)
            have hsub1 : u.row.val - 1 + 1 = k - 1 := by omega
            have hfin : (⟨u.row.val - 1 + 1, by omega⟩ : Fin k) = u.row := Fin.ext (by dsimp; omega)
            rw [hfin, hsub1, prefixXor_last (by omega)] at hstep
            have hodd : (Finset.univ : Finset (Fin k)).fold xor false dL = true :=
              C.odd_cut_all (jL.val : ℤ)
            rw [hodd] at hstep
            generalize dL u.row = a at hstep ⊢
            generalize prefixXor dL (u.row.val - 1) = b at hstep ⊢
            cases a <;> cases b <;> simp at hstep ⊢
      · by_cases huR : u.col = jR
        · -- Right cap column `jR` (symmetric to left cap column!)
          have hlo : 0 < u.col.val := by rw [huR]; omega
          have hhi : u.col.val + 1 < P.totalLen := huR ▸ hjR_lt
          let vL : GridPos k P.totalLen := ⟨u.row, ⟨u.col.val - 1, by omega⟩⟩
          let vR : GridPos k P.totalLen := ⟨u.row, ⟨u.col.val + 1, hhi⟩⟩
          let vU : GridPos k P.totalLen := ⟨rowUp (by omega) u.row, u.col⟩
          let vD : GridPos k P.totalLen := ⟨rowDown (by omega) u.row, u.col⟩
          have hnb := cylGrid_neighborFinset_interior hk u hlo hhi
          let dR : Fin k → Bool := fun i ↦ C.hEdge i ((jR.val : ℤ) - 1)
          have hnotR : (u, vR) ∉ T := by
            simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
              huR]
            rintro ⟨_, h1 | h2 | h3⟩
            · omega
            · have := congrArg Fin.val h2.1; omega
            · rcases h3 with ⟨_, hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
              · dsimp [vR] at hc; omega
              · have := congrArg Fin.val hc; dsimp [vR] at this; omega
              · have := congrArg Fin.val hc; dsimp [vR] at this; omega
              · have := congrArg Fin.val hc; dsimp [vR] at this; omega
          have hmemL : ((u, vL) ∈ T) ↔ dR u.row = true := by
            have hadj : (cylGrid k P.totalLen).Adj u vL :=
              (cylGrid_adj_iff u vL).2 (Or.inl ⟨rfl, Or.inr (by dsimp [vL]; omega)⟩)
            have hcolne : u.col ≠ vL.col := fun h ↦ by
              have := congrArg Fin.val h; dsimp [vL] at this; omega
            have h1 : vL.col.val + 1 = u.col.val := by dsimp [vL]; omega
            simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
              hadj, hcolne, false_and, or_false]
            have h1' : jR.val - 1 + 1 = jR.val := by omega
            simp [huR, hneRL, h1', dR, vL]
          have hmemD : ((u, vD) ∈ T) ↔
              (if u.row.val + 1 < k then prefixXor dR u.row.val = true else True) := by
            have hadj : (cylGrid k P.totalLen).Adj u vD :=
              (cylGrid_vert_adj_iff hk u vD rfl).2 (Or.inl rfl)
            have hrowne : u.row ≠ vD.row := (rowDown_ne_self hk u.row).symm
            simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
              hadj, hrowne, false_and, false_or]
            simp only [huR, hneRL, lt_irrefl, and_false, false_and, false_or, true_and, vD,
              rowDown_val]
            by_cases hlast : u.row.val + 1 < k
            · simp only [hlast, ↓reduceIte, Nat.mod_eq_of_lt hlast]
              have h1 : ¬ (u.row.val + 1) + 1 = u.row.val := by omega
              have h2 : ¬ u.row.val + 1 = k := by omega
              simp [h1, h2, dR]
            · have hk1 : u.row.val + 1 = k := by omega
              simp [hk1, Nat.mod_self]
          have hmemU : ((u, vU) ∈ T) ↔
              (if u.row.val = 0 then False else prefixXor dR (u.row.val - 1) = true) := by
            have hadj : (cylGrid k P.totalLen).Adj u vU :=
              (cylGrid_vert_adj_iff hk u vU rfl).2 (Or.inr rfl)
            have hrowne : u.row ≠ vU.row := (rowUp_ne_self hk u.row).symm
            simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
              hadj, hrowne, false_and, false_or]
            simp only [huR, hneRL, lt_irrefl, and_false, false_and, false_or, true_and, vU,
              rowUp_val]
            by_cases h0 : u.row.val = 0
            · simp only [h0, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
              have h1 : ¬ 0 + 1 = k - 1 := by omega
              have h3 : ¬ 0 + 1 = k := by omega
              simp [h1, h3]
            · have hmod : (u.row.val + k - 1) % k = u.row.val - 1 := by
                have : u.row.val + k - 1 = (u.row.val - 1) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              simp only [h0, ↓reduceIte, hmod]
              have h1 : ¬ u.row.val + 1 = u.row.val - 1 := by omega
              have h2 : u.row.val - 1 + 1 = u.row.val := by omega
              have h3 : ¬ (u.row.val + 1 = k ∧ u.row.val - 1 = 0) := by omega
              simp [h1, h2, h3, dR]
          have hfilt : ((cylGrid k P.totalLen).neighborFinset u).filter (fun v ↦ (u, v) ∈ T) =
              ({vL, vR, vU, vD} : Finset _).filter (fun v ↦ decide ((u, v) ∈ T) = true) := by
            rw [hnb]; ext v; simp [vL, vR, vU, vD]
          rw [hfilt]
          convert heven_of_xor ({vL, vR, vU, vD} : Finset _) (fun v ↦ decide ((u, v) ∈ T)) ?_
          have h12 : vL ≠ vR := fun h ↦ by
            have := congrArg (fun z : GridPos k P.totalLen ↦ z.col.val) h; dsimp [vL,
              vR] at this; omega
          have h13 : vL ≠ vU := fun h ↦ rowUp_ne_self hk u.row (congrArg GridPos.row h).symm
          have h14 : vL ≠ vD := fun h ↦ rowDown_ne_self hk u.row (congrArg GridPos.row h).symm
          have h23 : vR ≠ vU := fun h ↦ rowUp_ne_self hk u.row (congrArg GridPos.row h).symm
          have h24 : vR ≠ vD := fun h ↦ rowDown_ne_self hk u.row (congrArg GridPos.row h).symm
          have h34 : vU ≠ vD := fun h ↦ rowUp_ne_rowDown hk u.row (congrArg GridPos.row h)
          rw [Finset.fold_insert (by simp [h12, h13, h14]),
              Finset.fold_insert (by simp [h23, h24]),
              Finset.fold_insert (by simp [h34]),
              Finset.fold_singleton]
          simp only [hnotR, decide_false, Bool.false_xor, hmemL, hmemU, hmemD]
          by_cases h0 : u.row.val = 0
          · have hlt : 0 + 1 < k := by omega
            have hrow0 : u.row = ⟨0, by omega⟩ := Fin.ext h0
            simp only [h0, hlt, ↓reduceIte, decide_false, Bool.false_xor]
            rw [hrow0, prefixXor_zero (by omega)]
            cases dR ⟨0, by omega⟩ <;> decide
          · by_cases hlast : u.row.val + 1 < k
            · simp only [h0, hlast, ↓reduceIte]
              have hstep := prefixXor_succ dR (r := u.row.val - 1) (by omega)
              have hsub1 : u.row.val - 1 + 1 = u.row.val := by omega
              have hfin : (⟨u.row.val - 1 + 1, by omega⟩ : Fin k) = u.row :=
                Fin.ext (by dsimp; omega)
              rw [hfin, hsub1] at hstep
              rw [hstep]
              cases dR u.row <;> cases prefixXor dR (u.row.val - 1) <;> decide
            · simp only [h0, hlast, ↓reduceIte, decide_true]
              have hstep := prefixXor_succ dR (r := u.row.val - 1) (by omega)
              have hsub1 : u.row.val - 1 + 1 = k - 1 := by omega
              have hfin : (⟨u.row.val - 1 + 1, by omega⟩ : Fin k) = u.row :=
                Fin.ext (by dsimp; omega)
              rw [hfin, hsub1, prefixXor_last (by omega)] at hstep
              have hodd : (Finset.univ : Finset (Fin k)).fold xor false dR = true :=
                C.odd_cut_all ((jR.val : ℤ) - 1)
              rw [hodd] at hstep
              generalize dR u.row = a at hstep ⊢
              generalize prefixXor dR (u.row.val - 1) = b at hstep ⊢
              cases a <;> cases b <;> simp at hstep ⊢
        · -- Outside `[jL, jR]`: `0` outgoing edges!
          have hemp : ((cylGrid k P.totalLen).neighborFinset u).filter (fun v ↦ (u, v) ∈ T) =
            ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro v hv
            have hT := (Finset.mem_filter.1 hv).2
            simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ,
              true_and] at hT
            rcases hT.2 with ⟨h1, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hmid ⟨h1, h2⟩
            · exact huL h1
            · exact huR h1
          rw [hemp]; simp
  -- 2. Prove `IsCompressibleTwisting`: equivalent interior vertices have equal `twistingLocalSet`!
  have hComp : IsCompressibleTwisting (cylGrid k P.totalLen) P.gridComp T := by
    refine ⟨hTwist, ?_⟩
    intro u u' huu'
    rcases (P.gridComp_iff u u').1 huu' with rfl | ⟨hr, hui, hu'i, hmodP⟩
    · rfl
    · -- Both `u` and `u'` lie strictly inside `(jL, jR)` (`jL < fLen ≤ col < fLen + intLen ≤ jR`)
      have hmidU : jL.val < u.col.val ∧ u.col.val < jR.val := by
        rw [P.isInterior_iff] at hui; omega
      have hmidU' : jL.val < u'.col.val ∧ u'.col.val < jR.val := by
        rw [P.isInterior_iff] at hu'i; omega
      have ⟨hu1, hu2⟩ := P.interior_col_bounds hui
      have ⟨hu'1, hu'2⟩ := P.interior_col_bounds hu'i
      have htab := neighborIdx_cylGrid_interior hk u hu1 hu2
      have htab' := neighborIdx_cylGrid_interior hk u' hu'1 hu'2
      ext idx
      by_cases hidx : idx < 4
      · -- Check whether `u.row` is used by `C`; if not, BOTH sides are `false`!
        by_cases hused : ∃ z : ℤ, C.hEdge u.row z = true ∨ C.vEdge u.row z = true ∨
            C.vEdge (rowUp (by omega) u.row) z = true
        · have hqdvd : q ∣ P.rowPeriod u.row := hq_dvd u.row hused
          have hmodq : u.col.val % q = u'.col.val % q := by
            calc u.col.val % q = (u.col.val % P.rowPeriod u.row) % q :=
                  (Nat.mod_mod_of_dvd u.col.val hqdvd).symm
              _ = (u'.col.val % P.rowPeriod u.row) % q := by rw [hmodP]
              _ = u'.col.val % q := Nat.mod_mod_of_dvd u'.col.val hqdvd
          have hmodq_pred : (u.col.val - 1) % q = (u'.col.val - 1) % q := by
            have hqpos := C.hq
            have ha : u.col.val = (u.col.val - 1) + 1 := by omega
            have hb : u'.col.val = (u'.col.val - 1) + 1 := by omega
            by_cases ha0 : u.col.val % q = 0
            · have hb0 : u'.col.val % q = 0 := hmodq.symm.trans ha0
              have h1 : (u.col.val - 1) % q = q - 1 := by
                have : (u.col.val - 1) % q < q := Nat.mod_lt _ hqpos
                have hadd : ((u.col.val - 1) % q + 1) % q = 0 := by
                  rw [Nat.mod_add_mod, ← ha, ha0]
                by_cases hlt : (u.col.val - 1) % q + 1 < q
                · rw [Nat.mod_eq_of_lt hlt] at hadd; omega
                · omega
              have h2 : (u'.col.val - 1) % q = q - 1 := by
                have : (u'.col.val - 1) % q < q := Nat.mod_lt _ hqpos
                have hadd : ((u'.col.val - 1) % q + 1) % q = 0 := by
                  rw [Nat.mod_add_mod, ← hb, hb0]
                by_cases hlt : (u'.col.val - 1) % q + 1 < q
                · rw [Nat.mod_eq_of_lt hlt] at hadd; omega
                · omega
              rw [h1, h2]
            · have hb0 : u'.col.val % q ≠ 0 := fun h ↦ ha0 (hmodq.trans h)
              have h1 : (u.col.val - 1) % q = u.col.val % q - 1 := by
                have hlt : (u.col.val - 1) % q < q := Nat.mod_lt _ hqpos
                have hadd : ((u.col.val - 1) % q + 1) % q = u.col.val % q := by
                  rw [Nat.mod_add_mod, ← ha]
                by_cases hwrap : (u.col.val - 1) % q + 1 < q
                · rw [Nat.mod_eq_of_lt hwrap] at hadd; omega
                · have : (u.col.val - 1) % q + 1 = q := by omega
                  rw [this, Nat.mod_self] at hadd; exact absurd hadd.symm ha0
              have h2 : (u'.col.val - 1) % q = u'.col.val % q - 1 := by
                have hlt : (u'.col.val - 1) % q < q := Nat.mod_lt _ hqpos
                have hadd : ((u'.col.val - 1) % q + 1) % q = u'.col.val % q := by
                  rw [Nat.mod_add_mod, ← hb]
                by_cases hwrap : (u'.col.val - 1) % q + 1 < q
                · rw [Nat.mod_eq_of_lt hwrap] at hadd; omega
                · have : (u'.col.val - 1) % q + 1 = q := by omega
                  rw [this, Nat.mod_self] at hadd; exact absurd hadd.symm hb0
              rw [h1, h2, hmodq]
          -- Find the direction `d : GridDir` whose `interiorDirIdx k u.row d = idx`
          obtain ⟨d, rfl⟩ := exists_gridDir_interiorDirIdx_eq u.row hidx
          have hneL : u.col ≠ jL := fun h ↦ by have := congrArg Fin.val h; omega
          have hneR : u.col ≠ jR := fun h ↦ by have := congrArg Fin.val h; omega
          have hneL' : u'.col ≠ jL := fun h ↦ by have := congrArg Fin.val h; omega
          have hneR' : u'.col ≠ jR := fun h ↦ by have := congrArg Fin.val h; omega
          cases d with
          | left =>
            have hL1 : (cylGrid k P.totalLen).Adj u ⟨u.row, ⟨u.col.val - 1, by omega⟩⟩ :=
              (cylGrid_adj_iff _ _).2 (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩)
            have hL2 : (cylGrid k P.totalLen).Adj u' ⟨u'.row, ⟨u'.col.val - 1, by omega⟩⟩ :=
              (cylGrid_adj_iff _ _).2 (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩)
            conv_lhs => rw [← htab.1]
            conv_rhs => rw [hr, ← htab'.1]
            rw [mem_twistingLocalSet _ hL1, mem_twistingLocalSet _ hL2]
            have hcolne : u.col ≠ ⟨u.col.val - 1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            have hcolne' : u'.col ≠ ⟨u'.col.val - 1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
              hmidU.1, hmidU.2, hmidU'.1, hmidU'.2, hneL, hneR, hneL', hneR', false_and, or_false,
              hcolne, hcolne', show ¬ u.col.val + 1 = u.col.val - 1 by omega,
              show u.col.val - 1 + 1 = u.col.val by omega,
              show ¬ u'.col.val + 1 = u'.col.val - 1 by omega,
              show u'.col.val - 1 + 1 = u'.col.val by omega,
              hL1, hL2, true_and, false_or, or_false]
            rw [← hr, C.hEdge_eq_of_mod_eq u.row hmodq_pred]
          | right =>
            have hR1 : (cylGrid k P.totalLen).Adj u ⟨u.row, ⟨u.col.val + 1, hu2⟩⟩ :=
              (cylGrid_adj_iff _ _).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
            have hR2 : (cylGrid k P.totalLen).Adj u' ⟨u'.row, ⟨u'.col.val + 1, hu'2⟩⟩ :=
              (cylGrid_adj_iff _ _).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
            conv_lhs => rw [← htab.2.1]
            conv_rhs => rw [hr, ← htab'.2.1]
            rw [mem_twistingLocalSet _ hR1, mem_twistingLocalSet _ hR2]
            have hcolne : u.col ≠ ⟨u.col.val + 1, hu2⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this
            have hcolne' : u'.col ≠ ⟨u'.col.val + 1, hu'2⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this
            simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
              hmidU.1, hmidU.2, hmidU'.1, hmidU'.2, hneL, hneR, hneL', hneR', false_and, or_false,
              hcolne, hcolne', show ¬ (u.col.val + 1) + 1 = u.col.val by omega,
              show ¬ (u'.col.val + 1) + 1 = u'.col.val by omega,
              hR1, hR2, true_and, or_false]
            rw [← hr, C.hEdge_eq_of_mod_eq u.row hmodq]
          | up =>
            have hU1 : (cylGrid k P.totalLen).Adj u ⟨rowUp (by omega) u.row, u.col⟩ :=
              (cylGrid_vert_adj_iff hk u ⟨rowUp (by omega) u.row, u.col⟩ rfl).2 (Or.inr rfl)
            have hU2 : (cylGrid k P.totalLen).Adj u' ⟨rowUp (by omega) u'.row, u'.col⟩ :=
              (cylGrid_vert_adj_iff hk u' ⟨rowUp (by omega) u'.row, u'.col⟩ rfl).2 (Or.inr rfl)
            conv_lhs => rw [← htab.2.2.1]
            conv_rhs => rw [hr, ← htab'.2.2.1]
            rw [mem_twistingLocalSet _ hU1, mem_twistingLocalSet _ hU2]
            have hru : u.row ≠ rowUp (by omega) u.row := (rowUp_ne_self hk u.row).symm
            have hru' : u'.row ≠ rowUp (by omega) u'.row := (rowUp_ne_self hk u'.row).symm
            have hud : rowUp (by omega) u.row ≠ rowDown (by omega) u.row :=
              rowUp_ne_rowDown hk u.row
            have hud' : rowUp (by omega) u'.row ≠ rowDown (by omega) u'.row :=
              rowUp_ne_rowDown hk u'.row
            simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
              hmidU.1, hmidU.2, hmidU'.1, hmidU'.2, hneL, hneR, hneL', hneR', false_and, or_false,
              hru, hru', hud, hud', hU1, hU2, true_and, false_or]
            rw [← hr, C.vEdge_eq_of_mod_eq (rowUp (by omega) u.row) hmodq]
          | down =>
            have hD1 : (cylGrid k P.totalLen).Adj u ⟨rowDown (by omega) u.row, u.col⟩ :=
              (cylGrid_vert_adj_iff hk u ⟨rowDown (by omega) u.row, u.col⟩ rfl).2 (Or.inl rfl)
            have hD2 : (cylGrid k P.totalLen).Adj u' ⟨rowDown (by omega) u'.row, u'.col⟩ :=
              (cylGrid_vert_adj_iff hk u' ⟨rowDown (by omega) u'.row, u'.col⟩ rfl).2 (Or.inl rfl)
            conv_lhs => rw [← htab.2.2.2]
            conv_rhs => rw [hr, ← htab'.2.2.2]
            rw [mem_twistingLocalSet _ hD1, mem_twistingLocalSet _ hD2]
            have hrd : u.row ≠ rowDown (by omega) u.row := (rowDown_ne_self hk u.row).symm
            have hrd' : u'.row ≠ rowDown (by omega) u'.row := (rowDown_ne_self hk u'.row).symm
            have hdu : rowDown (by omega) u.row ≠ rowUp (by omega) u.row :=
              (rowUp_ne_rowDown hk u.row).symm
            have hdu' : rowDown (by omega) u'.row ≠ rowUp (by omega) u'.row :=
              (rowUp_ne_rowDown hk u'.row).symm
            simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
              hmidU.1, hmidU.2, hmidU'.1, hmidU'.2, hneL, hneR, hneL', hneR', false_and, or_false,
              hrd, hrd', hdu, hdu', hD1, hD2, true_and, false_or, or_false]
            rw [← hr, C.vEdge_eq_of_mod_eq u.row hmodq]
        · -- `u.row` is NOT used by `C`: BOTH `twistingLocalSet`s are `∅`!
          push Not at hused
          have hemp : ∀ w : GridPos k P.totalLen, w.row = u.row →
              jL.val < w.col.val → w.col.val < jR.val →
              twistingLocalSet (cylGrid k P.totalLen) T w = ∅ := by
            intro w hwr hw1 hw2
            rw [twistingLocalSet_eq_empty_iff hTwist w, fixesVertex_iff]
            intro v hv
            simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ,
              true_and] at hv
            rcases hv.2 with ⟨_, _, hcase⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
            · rcases hcase with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
              · rw [hwr] at h; exact (hused _).1 h
              · rw [hwr] at h; exact (hused _).1 h
              · rw [hwr] at h; exact (hused _).2.1 h
              · rw [hwr] at h; exact (hused _).2.2 h
            · have := congrArg Fin.val hc; omega
            · have := congrArg Fin.val hc; omega
          rw [hemp u rfl hmidU.1 hmidU.2, hemp u' hr.symm hmidU'.1 hmidU'.2]
      · have hnot : ∀ w : GridPos k P.totalLen, P.isInterior w.col →
            idx ∉ twistingLocalSet (cylGrid k P.totalLen) T w := by
          intro w hw hmem
          have hsub := twistingLocalSet_subset_range (cylGrid k P.totalLen) T w hmem
          have ⟨w1, w2⟩ := P.interior_col_bounds hw
          rw [cylGrid_degree_interior hk w w1 w2, Finset.mem_range] at hsub
          omega
        simp [hnot u hui, hnot u' hu'i]
  -- 3. Prove `TwistsEdge T u v ↔ s(u, v) = colCapEdge jL ∨ s(u, v) = colCapEdge jR`
  have hTwists : ∀ u v : GridPos k P.totalLen, (cylGrid k P.totalLen).Adj u v →
      (TwistsEdge T u v ↔ s(u, v) = colCapEdge P.hk jL ∨ s(u, v) = colCapEdge P.hk jR) := by
    intro u v hadj
    -- First check symmetry of `T` on every edge EXCEPT `colCapEdge jL` and `colCapEdge jR`!
    have hsym_noncap : ∀ a b : GridPos k P.totalLen, (cylGrid k P.totalLen).Adj a b →
        s(a, b) ≠ colCapEdge P.hk jL → s(a, b) ≠ colCapEdge P.hk jR →
        ((a, b) ∈ T → (b, a) ∈ T) := by
      intro a b hab hneL hneR haT
      have hba : (cylGrid k P.totalLen).Adj b a := (cylGrid k P.totalLen).symm.symm _ _ hab
      simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and] at haT ⊢
      refine ⟨hba, ?_⟩
      rcases haT.2 with ⟨ha1, ha2, hcase⟩ | ⟨haL, hcase⟩ | ⟨haR, hcase⟩
      · rcases hcase with ⟨hr, hc, hh⟩ | ⟨hr, hc, hh⟩ | ⟨hc, hr, hv⟩ | ⟨hc, hr, hv⟩
        · by_cases hbR : b.col = jR
          · right; right
            refine ⟨hbR, Or.inl ⟨hr.symm, hc, ?_⟩⟩
            have : (a.col.val : ℤ) = (jR.val : ℤ) - 1 := by rw [← hbR]; omega
            rw [← this, ← hr]; exact hh
          · left
            refine ⟨by omega, by have : b.col.val ≠ jR.val := fun h ↦ hbR (Fin.ext h); omega,
              Or.inr (Or.inl ⟨hr.symm, hc, by rw [← hr]; exact hh⟩)⟩
        · by_cases hbL : b.col = jL
          · right; left
            refine ⟨hbL, Or.inl ⟨hr.symm, hc, ?_⟩⟩
            rw [← hbL, ← hr]; exact hh
          · left
            refine ⟨by have : b.col.val ≠ jL.val := fun h ↦ hbL (Fin.ext h); omega, by omega,
              Or.inl ⟨hr.symm, hc, by rw [← hr]; exact hh⟩⟩
        · left
          refine ⟨hc ▸ ha1, hc ▸ ha2, Or.inr (Or.inr (Or.inr ⟨hc.symm, ?_, ?_⟩))⟩
          · rw [hr, rowUp_rowDown]
          · rw [hr, rowUp_rowDown, ← hc]; exact hv
        · left
          refine ⟨hc ▸ ha1, hc ▸ ha2, Or.inr (Or.inr (Or.inl ⟨hc.symm, ?_, ?_⟩))⟩
          · rw [hr, rowDown_rowUp]
          · rw [hr, ← hc]; exact hv
      · rcases hcase with ⟨hr, hc, hh⟩ | ⟨hc, hr, hp⟩ | ⟨hc, hr, hp⟩ | ⟨hc, hk1, hb0⟩
        · left
          have hint : 2 ≤ P.intLen :=
            (Nat.mul_le_mul (show 2 ≤ 2 * k by omega)
              (Nat.one_le_pow k (4 * k) (by omega))).trans P.intLen_ge
          refine ⟨by rw [← hc, haL]; omega, by rw [← hc, haL]; omega,
            Or.inr (Or.inl ⟨hr.symm, hc, by rw [← hr, haL]; exact hh⟩)⟩
        · right; left
          exact ⟨hc.symm.trans haL, Or.inr (Or.inr (Or.inl ⟨hc.symm, hr, hp⟩))⟩
        · right; left
          exact ⟨hc.symm.trans haL, Or.inr (Or.inl ⟨hc.symm, hr, hp⟩)⟩
        · exfalso; apply hneL
          have ha' : a = ⟨⟨k - 1, by omega⟩, jL⟩ := GridPos.ext (Fin.ext (by dsimp; omega)) haL
          have hb' : b = ⟨⟨0, by omega⟩, jL⟩ := GridPos.ext (Fin.ext hb0) (hc.symm.trans haL)
          rw [ha', hb']; rfl
      · rcases hcase with ⟨hr, hc, hh⟩ | ⟨hc, hr, hp⟩ | ⟨hc, hr, hp⟩ | ⟨hc, hk1, hb0⟩
        · left
          have hint : 2 ≤ P.intLen :=
            (Nat.mul_le_mul (show 2 ≤ 2 * k by omega)
              (Nat.one_le_pow k (4 * k) (by omega))).trans P.intLen_ge
          refine ⟨by rw [haR] at hc; omega, by rw [haR] at hc; omega,
            Or.inl ⟨hr.symm, hc, ?_⟩⟩
          have : (b.col.val : ℤ) = (jR.val : ℤ) - 1 := by rw [haR] at hc; omega
          rw [← hr, this]; exact hh
        · right; right
          exact ⟨hc.symm.trans haR, Or.inr (Or.inr (Or.inl ⟨hc.symm, hr, hp⟩))⟩
        · right; right
          exact ⟨hc.symm.trans haR, Or.inr (Or.inl ⟨hc.symm, hr, hp⟩)⟩
        · exfalso; apply hneR
          have ha' : a = ⟨⟨k - 1, by omega⟩, jR⟩ := GridPos.ext (Fin.ext (by dsimp; omega)) haR
          have hb' : b = ⟨⟨0, by omega⟩, jR⟩ := GridPos.ext (Fin.ext hb0) (hc.symm.trans haR)
          rw [ha', hb']; rfl
    have hcap_twists : ∀ j : Fin P.totalLen, (j = jL ∨ j = jR) →
        TwistsEdge T ⟨⟨k - 1, by omega⟩, j⟩ ⟨⟨0, by omega⟩, j⟩ := by
      intro j hj
      have hadjC : (cylGrid k P.totalLen).Adj ⟨⟨k - 1, by omega⟩, j⟩ ⟨⟨0, by omega⟩, j⟩ :=
        colCapEdge_mem_edgeSet hk j
      have h1 : (⟨⟨k - 1, by omega⟩, j⟩, ⟨⟨0, by omega⟩, j⟩) ∈ T := by
        rcases hj with rfl | rfl <;>
          simp [T, twistingOfPeriodicCycle, hadjC, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      have h2 : (⟨⟨0, by omega⟩, j⟩, ⟨⟨k - 1, by omega⟩, j⟩) ∉ T := by
        intro hmem
        have hpred := (Finset.mem_filter.1 hmem).2.2
        rcases hpred with ⟨h1', h2', _⟩ | ⟨_, hL⟩ | ⟨_, hR⟩
        · rcases hj with rfl | rfl <;> dsimp at h1' h2' <;> omega
        · rcases hL with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
          · have := congrArg Fin.val h; dsimp at this; omega
          · dsimp at h; omega
          · dsimp at h; omega
          · dsimp at h; omega
        · rcases hR with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
          · have := congrArg Fin.val h; dsimp at this; omega
          · dsimp at h; omega
          · dsimp at h; omega
          · dsimp at h; omega
      rw [twistsEdge_iff]
      simp [h1, h2]
    constructor
    · intro htw
      by_contra hneither
      push Not at hneither
      have hiff : (u, v) ∈ T ↔ (v, u) ∈ T :=
        ⟨hsym_noncap u v hadj hneither.1 hneither.2,
         hsym_noncap v u ((cylGrid k P.totalLen).symm.symm _ _ hadj)
           (by rw [Sym2.eq_swap]; exact hneither.1) (by rw [Sym2.eq_swap]; exact hneither.2)⟩
      rw [twistsEdge_iff] at htw
      simp only [hiff] at htw
      cases decide ((v, u) ∈ T) <;> simp at htw
    · rintro (heq | heq)
      · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcap_twists jL (Or.inl rfl)
        · exact (twistsEdge_comm T _ _).1 (hcap_twists jL (Or.inl rfl))
      · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcap_twists jR (Or.inr rfl)
        · exact (twistsEdge_comm T _ _).1 (hcap_twists jR (Or.inr rfl))
  -- 4. Outside `[jL, jR]`, `T` fixes every vertex
  have hout : ∀ u : GridPos k P.totalLen, u.col.val < jL.val ∨ jR.val < u.col.val →
      FixesVertex T u := by
    intro u hu
    rw [fixesVertex_iff]
    intro v hv
    simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv.2 with ⟨h1, h2, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
    · omega
    · have := congrArg Fin.val hc; omega
    · have := congrArg Fin.val hc; omega
  -- 5. On `jL < u.col < jR`, `FixesVertex T u` iff all 4 incident edges of `C` are `false`
  have hfix_mid : ∀ u : GridPos k P.totalLen, jL.val < u.col.val → u.col.val < jR.val →
      (FixesVertex T u ↔
        C.hEdge u.row ((u.col.val : ℤ) - 1) = false ∧
        C.hEdge u.row (u.col.val : ℤ) = false ∧
        C.vEdge (rowUp (by omega) u.row) (u.col.val : ℤ) = false ∧
        C.vEdge u.row (u.col.val : ℤ) = false) := by
    intro u h1 h2
    rw [fixesVertex_iff]
    have hneL : u.col ≠ jL := fun h ↦ by have := congrArg Fin.val h; omega
    have hneR : u.col ≠ jR := fun h ↦ by have := congrArg Fin.val h; omega
    have hu1 : 0 < u.col.val := by omega
    have hu2 : u.col.val + 1 < P.totalLen := by omega
    constructor
    · intro hfix
      refine ⟨?_, ?_, ?_, ?_⟩
      · cases h : C.hEdge u.row ((u.col.val : ℤ) - 1) with
        | false => rfl
        | true =>
          exfalso
          apply hfix ⟨u.row, ⟨u.col.val - 1, by omega⟩⟩
          have hadjL : (cylGrid k P.totalLen).Adj u ⟨u.row, ⟨u.col.val - 1, by omega⟩⟩ :=
            (cylGrid_adj_iff _ _).2 (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩)
          have hsub : ((u.col.val - 1 : ℕ) : ℤ) = (u.col.val : ℤ) - 1 := by omega
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadjL,
            Or.inl ⟨h1, h2, Or.inr (Or.inl ⟨rfl, by dsimp; omega, by rwa [hsub]⟩)⟩⟩
      · cases h : C.hEdge u.row (u.col.val : ℤ) with
        | false => rfl
        | true =>
          exfalso
          apply hfix ⟨u.row, ⟨u.col.val + 1, hu2⟩⟩
          have hadjR : (cylGrid k P.totalLen).Adj u ⟨u.row, ⟨u.col.val + 1, hu2⟩⟩ :=
            (cylGrid_adj_iff _ _).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadjR,
            Or.inl ⟨h1, h2, Or.inl ⟨rfl, rfl, h⟩⟩⟩
      · cases h : C.vEdge (rowUp (by omega) u.row) (u.col.val : ℤ) with
        | false => rfl
        | true =>
          exfalso
          apply hfix ⟨rowUp (by omega) u.row, u.col⟩
          have hadjU : (cylGrid k P.totalLen).Adj u ⟨rowUp (by omega) u.row, u.col⟩ :=
            (cylGrid_vert_adj_iff hk u ⟨rowUp (by omega) u.row, u.col⟩ rfl).2 (Or.inr rfl)
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadjU,
            Or.inl ⟨h1, h2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h⟩))⟩⟩
      · cases h : C.vEdge u.row (u.col.val : ℤ) with
        | false => rfl
        | true =>
          exfalso
          apply hfix ⟨rowDown (by omega) u.row, u.col⟩
          have hadjD : (cylGrid k P.totalLen).Adj u ⟨rowDown (by omega) u.row, u.col⟩ :=
            (cylGrid_vert_adj_iff hk u ⟨rowDown (by omega) u.row, u.col⟩ rfl).2 (Or.inl rfl)
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadjD,
            Or.inl ⟨h1, h2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩))⟩⟩
    · rintro ⟨hL, hR, hU, hD⟩ v hv
      simp only [T, twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv.2 with ⟨_, _, hcase⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
      · rcases hcase with ⟨_, _, hh⟩ | ⟨_, hc, hh⟩ | ⟨_, _, hv'⟩ | ⟨_, _, hv'⟩
        · rw [hR] at hh; exact Bool.false_ne_true hh
        · have : (v.col.val : ℤ) = (u.col.val : ℤ) - 1 := by omega
          rw [this, hL] at hh; exact Bool.false_ne_true hh
        · rw [hD] at hv'; exact Bool.false_ne_true hv'
        · rw [hU] at hv'; exact Bool.false_ne_true hv'
      · exact hneL hc
      · exact hneR hc
  exact ⟨hComp, hTwists, hout, hfix_mid⟩

/-- Characterization of directed-edge membership in `twistingOfPeriodicCycle C jL jR` on the
strict interior `jL < u.col < jR` for each of the four cardinal neighbors of `u`. -/
theorem mem_twistingOfPeriodicCycle_mid {k L q : ℕ} {hk : 3 ≤ k}
    (C : PeriodicCycle k q hk) (jL jR : Fin L) (u : GridPos k L)
    (hu1 : jL.val < u.col.val) (hu2 : u.col.val < jR.val) :
    ((u, ⟨u.row, ⟨u.col.val - 1, by omega⟩⟩) ∈ twistingOfPeriodicCycle C jL jR ↔
      C.hEdge u.row ((u.col.val : ℤ) - 1) = true) ∧
    ((u, ⟨u.row, ⟨u.col.val + 1, by omega⟩⟩) ∈ twistingOfPeriodicCycle C jL jR ↔
      C.hEdge u.row (u.col.val : ℤ) = true) ∧
    ((u, ⟨rowUp (by omega) u.row, u.col⟩) ∈ twistingOfPeriodicCycle C jL jR ↔
      C.vEdge (rowUp (by omega) u.row) (u.col.val : ℤ) = true) ∧
    ((u, ⟨rowDown (by omega) u.row, u.col⟩) ∈ twistingOfPeriodicCycle C jL jR ↔
      C.vEdge u.row (u.col.val : ℤ) = true) := by
  have hneL : u.col ≠ jL := fun h ↦ by have := congrArg Fin.val h; omega
  have hneR : u.col ≠ jR := fun h ↦ by have := congrArg Fin.val h; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hadj : (cylGrid k L).Adj u ⟨u.row, ⟨u.col.val - 1, by omega⟩⟩ :=
      (cylGrid_adj_iff _ _).2 (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩)
    have hcolne : u.col ≠ ⟨u.col.val - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hsub : ((u.col.val - 1 : ℕ) : ℤ) = (u.col.val : ℤ) - 1 := by omega
    simp only [twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
      hadj, hu1, hu2, hneL, hneR, false_and, or_false, hcolne,
      show ¬ u.col.val + 1 = u.col.val - 1 by omega,
      show u.col.val - 1 + 1 = u.col.val by omega, hsub, false_or]
  · have hadj : (cylGrid k L).Adj u ⟨u.row, ⟨u.col.val + 1, by omega⟩⟩ :=
      (cylGrid_adj_iff _ _).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
    have hcolne : u.col ≠ ⟨u.col.val + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
      hadj, hu1, hu2, hneL, hneR, false_and, or_false, hcolne,
      show ¬ (u.col.val + 1) + 1 = u.col.val by omega]
  · have hadj : (cylGrid k L).Adj u ⟨rowUp (by omega) u.row, u.col⟩ :=
      (cylGrid_vert_adj_iff hk u ⟨rowUp (by omega) u.row, u.col⟩ rfl).2 (Or.inr rfl)
    have hru : u.row ≠ rowUp (by omega) u.row := (rowUp_ne_self hk u.row).symm
    have hud : rowUp (by omega) u.row ≠ rowDown (by omega) u.row := rowUp_ne_rowDown hk u.row
    simp only [twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
      hadj, hu1, hu2, hneL, hneR, false_and, or_false, hru, hud, false_or]
  · have hadj : (cylGrid k L).Adj u ⟨rowDown (by omega) u.row, u.col⟩ :=
      (cylGrid_vert_adj_iff hk u ⟨rowDown (by omega) u.row, u.col⟩ rfl).2 (Or.inl rfl)
    have hrd : u.row ≠ rowDown (by omega) u.row := (rowDown_ne_self hk u.row).symm
    have hdu : rowDown (by omega) u.row ≠ rowUp (by omega) u.row := (rowUp_ne_rowDown hk u.row).symm
    simp only [twistingOfPeriodicCycle, Finset.mem_filter, Finset.mem_univ, true_and,
      hadj, hu1, hu2, hneL, hneR, false_and, or_false, hrd, hdu, false_or]

end PeriodicTwistings

end Papers.arxiv_2407_17947
