module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Lotfi, Ian McQuillan, Steven Rayan, "A
   Graph-Based Classical and Quantum Approach to Deterministic L-System Inference",
   arXiv:2411.19906, https://arxiv.org/abs/2411.19906. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Flatten
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 0L-Systems, D0L-Systems, and String Slicing

This module formalizes Section 2 (`def-l`, `main.tex:163–204`) of Lotfi, McQuillan, and Rayan,
*"A Graph-Based Classical and Quantum Approach to Deterministic L-System Inference"*
(`arXiv:2411.19906`): 1-indexed string slicing `S[i:j]`, context-free L-systems (0L-systems),
deterministic 0L-systems (D0L-systems), direct derivations, derivations with explicit production
assignments `σ_d`, trace compatibility, and the D0L inductive inference problem (D0LII).

## Main definitions

* `Papers.arxiv_2411_19906.slice`: 1-indexed substring `S[i:j]` for `1 ≤ i ≤ j ≤ |S| + 1`.
* `Papers.arxiv_2411_19906.LSystem`: a 0L-system `G = (V, ω, P)` with finite production set.
* `Papers.arxiv_2411_19906.LSystem.IsPartialD0L`, `Papers.arxiv_2411_19906.LSystem.IsD0L`:
  partial determinism and determinism predicates.
* `Papers.arxiv_2411_19906.LSystem.Derives`: single parallel derivation step `μ ⇒ ν`.
* `Papers.arxiv_2411_19906.LSystem.IsCompatible`: trace compatibility for `θ = (w_0, …, w_m)`.
* `Papers.arxiv_2411_19906.LSystem.Derivation`: explicit derivation with production map `σ_d`.
* `Papers.arxiv_2411_19906.D0LRule`: functional representation of a D0L-system `(ω, h)`.

## Main results

* `Papers.arxiv_2411_19906.slice_append_slice`: adjacent slices concatenate seamlessly.
* `Papers.arxiv_2411_19906.LSystem.isCompatible_iff_nonempty_derivation`: trace compatibility
  is equivalent to the existence of a derivation `(θ, σ_d)`.
* `Papers.arxiv_2411_19906.LSystem.derives_iff_flatMap`: for a D0L-system, direct derivation
  `μ ⇒ ν` holds iff `ν = μ.flatMap h`.
* `Papers.arxiv_2411_19906.LSystem.eq_nil_succ_of_isCompatible`: any compatible sequence
  propagates empty words (`w_i = ε → w_{i+1} = ε`).
-/

public section

namespace Papers.arxiv_2411_19906

universe u

/-! ### 1-indexed string slicing `S[i:j]` -/

/-- The 1-indexed substring `S[i:j]` of `S` for `1 ≤ i ≤ j ≤ S.length + 1`, matching
`main.tex:169–174`: empty when `i = j`, characters at 1-based positions `i, …, j - 1` otherwise. -/
def slice {V : Type u} (S : List V) (i j : ℕ) : List V :=
  (S.drop (i - 1)).take (j - i)

@[simp]
theorem slice_self {V : Type u} (S : List V) (i : ℕ) : slice S i i = [] := by
  simp [slice]

theorem slice_full {V : Type u} (S : List V) : slice S 1 (S.length + 1) = S := by
  simp [slice]

theorem slice_eq_take_drop {V : Type u} (S : List V) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    slice S i j = (S.take (j - 1)).drop (i - 1) := by
  rw [slice, List.drop_take]
  congr 1
  omega

theorem slice_length {V : Type u} (S : List V) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ S.length + 1) :
    (slice S i j).length = j - i := by
  simp only [slice, List.length_take, List.length_drop]
  omega

/-- Adjacent 1-indexed slices `S[i:k]` and `S[k:j]` concatenate to `S[i:j]`. -/
theorem slice_append_slice {V : Type u} (S : List V) {i k j : ℕ}
    (hi : 1 ≤ i) (hik : i ≤ k) (hkj : k ≤ j) :
    slice S i k ++ slice S k j = slice S i j := by
  rw [slice, slice, slice]
  have h1 : k - 1 = (i - 1) + (k - i) := by omega
  have h2 : j - i = (k - i) + (j - k) := by omega
  rw [h1, ← List.drop_drop, h2, List.take_add]

/-- A contiguous chain of 1-indexed slice endpoints `1 = s_0 ≤ s_1 ≤ … ≤ s_n = |S| + 1`
partitions `S` into slices whose concatenation is `S`. -/
theorem flatten_ofFn_slice {V : Type u} (S : List V) {n : ℕ}
    (s e : Fin n → ℕ) (hn : 0 < n)
    (hstart : s ⟨0, hn⟩ = 1)
    (hend : e ⟨n - 1, by omega⟩ = S.length + 1)
    (hle : ∀ j : Fin n, s j ≤ e j)
    (hstep : ∀ (j : ℕ) (hj : j + 1 < n), e ⟨j, by omega⟩ = s ⟨j + 1, hj⟩) :
    (List.ofFn fun j : Fin n ↦ slice S (s j) (e j)).flatten = S := by
  have haux : ∀ k (hk : k < n),
      (List.ofFn fun j : Fin (k + 1) ↦ slice S (s ⟨j.val, by omega⟩) (e ⟨j.val, by omega⟩)).flatten
        = slice S 1 (e ⟨k, hk⟩) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
        List.append_nil, Fin.val_zero]
      rw [hstart]
    | succ k ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hge1 : 1 ≤ e ⟨k, by omega⟩ := by
        have hmono : ∀ r (hr : r < n), 1 ≤ s ⟨r, hr⟩ ∧ 1 ≤ e ⟨r, hr⟩ := by
          intro r hr
          induction r with
          | zero =>
            have h0 := hle ⟨0, hr⟩
            rw [hstart] at h0 ⊢
            exact ⟨le_rfl, h0⟩
          | succ r ihr =>
            have hprev := ihr (by omega)
            have hsr : s ⟨r + 1, hr⟩ = e ⟨r, by omega⟩ := (hstep r hr).symm
            have hler := hle ⟨r + 1, hr⟩
            exact ⟨hsr ▸ hprev.2, le_trans (hsr ▸ hprev.2) hler⟩
        exact (hmono k (by omega)).2
      rw [← hstep k hk]
      exact slice_append_slice S le_rfl hge1 (by rw [hstep k hk]; exact hle ⟨k + 1, hk⟩)
  have hlast := haux (n - 1) (by omega)
  rw [hend, slice_full] at hlast
  convert hlast using 2
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_ofFn]

/-- If `S = (xs).flatten`, then the `j`-th piece `xs[j]` equals the 1-indexed slice starting at
`1 + ∑_{r < j} |xs[r]|` of length `|xs[j]|`. -/
theorem slice_flatten_getElem {V : Type u} (xs : List (List V)) (j : Fin xs.length) :
    let startPos := ((xs.take j.val).map List.length).sum + 1
    slice xs.flatten startPos (startPos + xs[j].length) = xs[j] := by
  intro startPos
  have hsplit : xs = xs.take j.val ++ xs[j.val] :: xs.drop (j.val + 1) := by
    have h1 := List.take_append_drop j.val xs
    have h2 : xs.drop j.val = xs[j.val] :: xs.drop (j.val + 1) :=
      List.drop_eq_getElem_cons j.isLt
    rw [h2] at h1
    exact h1.symm
  have hflat : xs.flatten =
      (xs.take j.val).flatten ++ (xs[j.val] ++ (xs.drop (j.val + 1)).flatten) := by
    have h := congrArg List.flatten hsplit
    simpa only [List.flatten_append, List.flatten_cons] using h
  have hlen : (xs.take j.val).flatten.length = startPos - 1 := by
    simp [startPos, List.length_flatten]
  rw [slice, hflat, ← hlen, List.drop_left]
  have hsub : startPos + xs[j.val].length - startPos = xs[j.val].length := by omega
  simpa only [Fin.getElem_fin] using (by rw [hsub, List.take_left] :
    (xs[j.val] ++ (xs.drop (j.val + 1)).flatten).take (startPos + xs[j.val].length - startPos) =
      xs[j.val])

/-- Every character occurring in a slice `slice S i j` occurs in `S`. -/
theorem mem_of_mem_slice {V : Type u} {S : List V} {i j : ℕ} {a : V}
    (ha : a ∈ slice S i j) : a ∈ S :=
  List.mem_of_mem_drop (List.mem_of_mem_take ha)

/-! ### 0L-Systems and D0L-Systems -/

/-- A context-free L-system (0L-system) `G = (V, ω, P)` over an alphabet `V`, consisting of a
starting word `axiomWord : List V` and a finite production set `productions : Finset (V × List V)`
(`main.tex:183–185`). -/
@[ext]
structure LSystem (V : Type u) where
  /-- The axiom (starting word) `ω ∈ V^*`. -/
  axiomWord : List V
  /-- The finite set of productions `P ⊆ V × V^*`. -/
  productions : Finset (V × List V)

namespace LSystem

variable {V : Type u}

/-- A 0L-system is a partial D0L-system if every predecessor symbol has at most one production
(`main.tex:185`). -/
def IsPartialD0L (G : LSystem V) : Prop :=
  ∀ a x y, (a, x) ∈ G.productions → (a, y) ∈ G.productions → x = y

theorem isPartialD0L_iff (G : LSystem V) :
    G.IsPartialD0L ↔ ∀ a x y, (a, x) ∈ G.productions → (a, y) ∈ G.productions → x = y := by rfl

theorem IsPartialD0L.unique {G : LSystem V} (h : G.IsPartialD0L) {a : V} {x y : List V}
    (hx : (a, x) ∈ G.productions) (hy : (a, y) ∈ G.productions) : x = y :=
  h a x y hx hy

/-- A 0L-system is deterministic (a D0L-system) if every symbol `a ∈ V` has a unique production
`a → x` in `P` (`main.tex:185`). -/
def IsD0L (G : LSystem V) : Prop :=
  ∀ a : V, ∃! x : List V, (a, x) ∈ G.productions

theorem isD0L_iff (G : LSystem V) :
    G.IsD0L ↔ ∀ a : V, ∃! x : List V, (a, x) ∈ G.productions := by rfl

theorem isPartialD0L_of_isD0L {G : LSystem V} (h : G.IsD0L) : G.IsPartialD0L := by
  intro a x y hx hy
  obtain ⟨z, _, hz⟩ := h a
  exact (hz x hx).trans (hz y hy).symm

/-- Single parallel direct derivation step `μ ⇒ ν` in a 0L-system `G` (`main.tex:186`):
`μ = a_1 ⋯ a_n` directly derives `ν = x_1 ⋯ x_n` where `a_j → x_j ∈ P` for each `j`. -/
def Derives (G : LSystem V) (μ ν : List V) : Prop :=
  ∃ xs : List (List V),
    ∃ hlen : xs.length = μ.length,
    (∀ (j : ℕ) (hj : j < μ.length), (μ[j], xs[j]'(hlen ▸ hj)) ∈ G.productions) ∧
    ν = xs.flatten

theorem derives_iff (G : LSystem V) (μ ν : List V) :
    G.Derives μ ν ↔
      ∃ xs : List (List V),
        ∃ hlen : xs.length = μ.length,
        (∀ (j : ℕ) (hj : j < μ.length), (μ[j], xs[j]'(hlen ▸ hj)) ∈ G.productions) ∧
        ν = xs.flatten := by rfl

theorem derives_nil_iff (G : LSystem V) (ν : List V) : G.Derives [] ν ↔ ν = [] := by
  constructor
  · rintro ⟨xs, hlen, -, rfl⟩
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  · rintro rfl
    exact ⟨[], rfl, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, rfl⟩

/-- A sequence `θ = (w_0, …, w_m)` is compatible with a 0L-system `G` if `w_0 = ω` and
`w_i ⇒ w_{i+1}` for all `0 ≤ i < m` (`main.tex:190, 195`). -/
def IsCompatible {m : ℕ} (G : LSystem V) (θ : Fin (m + 1) → List V) : Prop :=
  θ 0 = G.axiomWord ∧ ∀ i : Fin m, G.Derives (θ i.castSucc) (θ i.succ)

theorem isCompatible_iff {m : ℕ} (G : LSystem V) (θ : Fin (m + 1) → List V) :
    G.IsCompatible θ ↔
      θ 0 = G.axiomWord ∧ ∀ i : Fin m, G.Derives (θ i.castSucc) (θ i.succ) := by rfl

theorem IsCompatible.axiom_eq {m : ℕ} {G : LSystem V} {θ : Fin (m + 1) → List V}
    (h : G.IsCompatible θ) : θ 0 = G.axiomWord :=
  h.1

theorem IsCompatible.step {m : ℕ} {G : LSystem V} {θ : Fin (m + 1) → List V}
    (h : G.IsCompatible θ) (i : Fin m) : G.Derives (θ i.castSucc) (θ i.succ) :=
  h.2 i

/-- Any sequence compatible with a 0L-system propagates empty words: if `w_i = ε` then
`w_{i+1} = ε`. -/
theorem eq_nil_succ_of_isCompatible {m : ℕ} {G : LSystem V} {θ : Fin (m + 1) → List V}
    (h : G.IsCompatible θ) (i : Fin m) (hi : θ i.castSucc = []) : θ i.succ = [] := by
  have hd := h.2 i
  rw [hi] at hd
  exact (derives_nil_iff G _).1 hd

/-- An explicit derivation `d` of a trace `θ = (w_0, …, w_m)` in `G` (`main.tex:189–193`),
carrying the production assignment function `σ_d(i, j) = A_j → α_j ∈ P`. -/
structure Derivation {m : ℕ} (G : LSystem V) (θ : Fin (m + 1) → List V) where
  /-- The trace starts at the axiom of `G`. -/
  haxiom : θ 0 = G.axiomWord
  /-- The successor word assigned by `σ_d(i, j)` to the `j`-th character of `w_i`. -/
  succWord : (i : Fin m) → Fin (θ i.castSucc).length → List V
  /-- Every assigned pair `(w_i[j], succWord i j)` belongs to `G.productions`. -/
  mem_productions :
    ∀ (i : Fin m) (j : Fin (θ i.castSucc).length),
      ((θ i.castSucc)[j], succWord i j) ∈ G.productions
  /-- Concatenating `succWord i j` across `j` produces `w_{i+1}`. -/
  flatten_eq : ∀ i : Fin m, (List.ofFn (succWord i)).flatten = θ i.succ

/-- Trace compatibility is equivalent to the existence of an explicit derivation `(θ, σ_d)`. -/
theorem isCompatible_iff_nonempty_derivation {m : ℕ} (G : LSystem V) (θ : Fin (m + 1) → List V) :
    G.IsCompatible θ ↔ Nonempty (Derivation G θ) := by
  constructor
  · rintro ⟨hax, hstep⟩
    choose xs hlen hmem hflat using hstep
    refine ⟨⟨hax, fun i j ↦ (xs i)[j.val]'(by rw [hlen i]; exact j.isLt),
      fun i j ↦ hmem i j.val j.isLt, fun i ↦ ?_⟩⟩
    rw [hflat i]
    congr 1
    refine List.ext_getElem (by simp [hlen i]) fun j hj₁ hj₂ ↦ ?_
    simp
  · rintro ⟨d⟩
    refine ⟨d.haxiom, fun i ↦ ⟨List.ofFn (d.succWord i), List.length_ofFn, ?_,
      (d.flatten_eq i).symm⟩⟩
    intro j hj
    simpa using d.mem_productions i ⟨j, hj⟩

/-- The unique production map `h : V → List V` determined by a D0L-system. -/
noncomputable def ruleOfIsD0L {G : LSystem V} (hG : G.IsD0L) (a : V) : List V :=
  (hG a).choose

theorem mem_productions_ruleOfIsD0L {G : LSystem V} (hG : G.IsD0L) (a : V) :
    (a, ruleOfIsD0L hG a) ∈ G.productions :=
  (hG a).choose_spec.1

theorem eq_ruleOfIsD0L_of_mem {G : LSystem V} (hG : G.IsD0L) {a : V} {x : List V}
    (hx : (a, x) ∈ G.productions) : x = ruleOfIsD0L hG a :=
  (hG a).choose_spec.2 x hx

/-- For a D0L-system, direct derivation `μ ⇒ ν` holds iff `ν = μ.flatMap h`. -/
theorem derives_iff_flatMap {G : LSystem V} (hG : G.IsD0L) (μ ν : List V) :
    G.Derives μ ν ↔ ν = μ.flatMap (ruleOfIsD0L hG) := by
  constructor
  · rintro ⟨xs, hlen, hmem, rfl⟩
    rw [List.flatMap_def]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ ?_
    have hj : j < μ.length := by omega
    rw [List.getElem_map]
    exact eq_ruleOfIsD0L_of_mem hG (hmem j hj)
  · rintro rfl
    refine ⟨μ.map (ruleOfIsD0L hG), by simp, ?_, List.flatMap_def⟩
    intro j hj
    rw [List.getElem_map]
    exact mem_productions_ruleOfIsD0L hG μ[j]

/-- Build a D0L-system `LSystem V` over a finite alphabet from an axiom and total rule function. -/
def ofRule [Fintype V] [DecidableEq V] (ω : List V) (h : V → List V) : LSystem V where
  axiomWord := ω
  productions := Finset.univ.image fun a : V ↦ (a, h a)

theorem ofRule_isD0L [Fintype V] [DecidableEq V] (ω : List V) (h : V → List V) :
    (ofRule ω h).IsD0L := by
  intro a
  refine ⟨h a, Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨b, -, hba⟩ := Finset.mem_image.1 hx
  rcases Prod.mk.inj hba with ⟨rfl, rfl⟩
  rfl

theorem ofRule_derives_iff [Fintype V] [DecidableEq V] (ω : List V) (h : V → List V)
    (μ ν : List V) : (ofRule ω h).Derives μ ν ↔ ν = μ.flatMap h := by
  have hD0L := ofRule_isD0L ω h
  rw [derives_iff_flatMap hD0L]
  have hfun : ruleOfIsD0L hD0L = h := by
    funext a
    symm
    exact eq_ruleOfIsD0L_of_mem hD0L (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩)
  rw [hfun]

theorem ofRule_isCompatible_iff [Fintype V] [DecidableEq V] {m : ℕ}
    (ω : List V) (h : V → List V) (θ : Fin (m + 1) → List V) :
    (ofRule ω h).IsCompatible θ ↔
      θ 0 = ω ∧ ∀ i : Fin m, θ i.succ = (θ i.castSucc).flatMap h := by
  simp only [IsCompatible, ofRule_derives_iff]
  rfl

/-- Over a finite alphabet `V`, existence of a compatible D0L-system `G = (V, ω, P)` is equivalent
to existence of a total homomorphism rule `h : V → List V` generating every step of `θ`. -/
theorem exists_isD0L_isCompatible_iff_exists_rule [Finite V] {m : ℕ}
    (θ : Fin (m + 1) → List V) :
    (∃ G : LSystem V, G.IsD0L ∧ G.IsCompatible θ) ↔
      ∃ h : V → List V, ∀ i : Fin m, θ i.succ = (θ i.castSucc).flatMap h := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨G, hG, -, hstep⟩
    exact ⟨ruleOfIsD0L hG, fun i ↦ (derives_iff_flatMap hG _ _).1 (hstep i)⟩
  · rintro ⟨h, hh⟩
    exact ⟨ofRule (θ 0) h, ofRule_isD0L (θ 0) h,
      (ofRule_isCompatible_iff (θ 0) h θ).2 ⟨rfl, hh⟩⟩

end LSystem

/-- Functional presentation of a D0L-system `(ω, h)` over an arbitrary (possibly infinite) alphabet
`V`, avoiding a `[Fintype V]` restriction when only the deterministic rule map is needed. -/
@[ext]
structure D0LRule (V : Type u) where
  /-- The axiom word `ω ∈ V^*`. -/
  axiomWord : List V
  /-- The deterministic production function `h : V → V^*`. -/
  rule : V → List V

namespace D0LRule

variable {V : Type u}

/-- A sequence `θ = (w_0, …, w_m)` is compatible with `G = (ω, h)` if `w_0 = ω` and
`w_{i+1} = w_i.flatMap h` for all `0 ≤ i < m`. -/
def IsCompatible {m : ℕ} (G : D0LRule V) (θ : Fin (m + 1) → List V) : Prop :=
  θ 0 = G.axiomWord ∧ ∀ i : Fin m, θ i.succ = (θ i.castSucc).flatMap G.rule

theorem isCompatible_iff {m : ℕ} (G : D0LRule V) (θ : Fin (m + 1) → List V) :
    G.IsCompatible θ ↔
      θ 0 = G.axiomWord ∧ ∀ i : Fin m, θ i.succ = (θ i.castSucc).flatMap G.rule := by rfl

theorem IsCompatible.axiom_eq {m : ℕ} {G : D0LRule V} {θ : Fin (m + 1) → List V}
    (h : G.IsCompatible θ) : θ 0 = G.axiomWord :=
  h.1

theorem IsCompatible.step {m : ℕ} {G : D0LRule V} {θ : Fin (m + 1) → List V}
    (h : G.IsCompatible θ) (i : Fin m) : θ i.succ = (θ i.castSucc).flatMap G.rule :=
  h.2 i

/-- Convert a `D0LRule` over a finite alphabet to an `LSystem` with explicit production set. -/
def toLSystem [Fintype V] [DecidableEq V] (G : D0LRule V) : LSystem V :=
  LSystem.ofRule G.axiomWord G.rule

theorem toLSystem_isD0L [Fintype V] [DecidableEq V] (G : D0LRule V) : G.toLSystem.IsD0L :=
  LSystem.ofRule_isD0L G.axiomWord G.rule

theorem toLSystem_isCompatible_iff [Fintype V] [DecidableEq V] {m : ℕ}
    (G : D0LRule V) (θ : Fin (m + 1) → List V) :
    G.toLSystem.IsCompatible θ ↔ G.IsCompatible θ :=
  LSystem.ofRule_isCompatible_iff G.axiomWord G.rule θ

end D0LRule

attribute [nolint defsWithUnderscore]
  slice LSystem.axiomWord LSystem.productions LSystem.IsPartialD0L LSystem.IsD0L LSystem.Derives
  LSystem.IsCompatible LSystem.Derivation.succWord LSystem.ruleOfIsD0L LSystem.ofRule
  D0LRule.axiomWord D0LRule.rule D0LRule.IsCompatible D0LRule.toLSystem

end Papers.arxiv_2411_19906
