module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xizhi Liu, Jie Ma, Tianhen Wang, Tianming
   Zhu, "Uniquely colorable hypergraphs", arXiv:2409.01654, https://arxiv.org/abs/2409.01654v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01654.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Fiber Structure of Inequivalent Colorings for `arXiv:2409.01654`

Formalization of the cyclic fiber-image structure of inequivalent $k$-colorings in Xizhi Liu, Jie
Ma, Tianhen Wang, and Tianming Zhu, *Uniquely colorable hypergraphs* (`arXiv:2409.01654`), proved
in Lean with standard Lean axioms.

## Main declarations

- `IsCyclicFiberPair`, `isCyclicFiberPair_def`, `isCyclicFiberPair_iff`, `HasCyclicFiberStructure`,
  `hasCyclicFiberStructure_def`, `hasCyclicFiberStructure_iff`
- `cycNext`, `cycB`, `cycC`, `cycRot`, `cycFlipC`, `cycFlipD`, `isCyclicFiberPair_rot`,
  `isCyclicFiberPair_flip`, `card_mul_sum_le_of_le_sdiff`
- `cyclic_structure_literal_counterexample`, `cyclic_structure_exists_pair`,
  `cyclic_structure_exists`, `IsCyclicFiberPair.three_le`, `cyclic_structure_card_ge_three`

## Source correspondence

- `main.tex`:
  - Lines `2202–2435`: `IsCyclicFiberPair`,
    `HasCyclicFiberStructure`, `cyclic_structure_literal_counterexample`,
    `cyclic_structure_exists_pair`, `cyclic_structure_exists`, `IsCyclicFiberPair.three_le`,
    `cyclic_structure_card_ge_three`.

## Formalization Notes

- In `main.tex` lines `2202–2211` (`\label{PROP:cyclic-structure}`
  (i)), the displayed proposition statement omits the hypothesis $\vartheta \not\cong \varphi$,
  which the proof explicitly uses on line `2217` ("which is ensured by the assumption that
  $\vartheta \not\cong \varphi$"). When $\vartheta = \varphi$, every nonempty color fiber has
  singleton $\vartheta$-image rather than a $2$-element cyclic pair.
  `cyclic_structure_literal_counterexample` exhibits `completePartite3_222` ($K_{2,2,2}^{(3)}$)
  with $\varphi = \vartheta = \text{`completePartite3_222_coloring`}$ satisfying all standing and
  displayed hypotheses while admitting no cyclic fiber structure of size $t \ge 2$, and
  `cyclic_structure_exists` / `cyclic_structure_exists_pair` prove the repaired statement assuming
  `¬ HomEquiv H (complete r (Fin k)) ϑ φ`.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2409_01654

/-! ### 1. Cyclic fiber-image predicate and symmetry helpers -/

section CyclicPredicate

/-- Embeddings $c, d : \mathrm{Fin}\,t \hookrightarrow \mathrm{Fin}\,k$ ($t \ge 2$) witness a
**cyclic fiber-image pair** for $(\varphi, \vartheta)$ if
$\vartheta(\varphi^{-1}(c_i)) = \{d_i, d_{(i+1) \bmod t}\}$ for every $i \in \mathrm{Fin}\,t$. -/
def IsCyclicFiberPair {V : Type*} [Fintype V] {k : ℕ} (φ ϑ : V → Fin k) {t : ℕ} (ht : 2 ≤ t)
    (c d : Fin t ↪ Fin k) : Prop :=
  ∀ i : Fin t, (fiberFinset φ (c i)).image ϑ = {d i, d ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩}

/-- Definitional unfolding of `IsCyclicFiberPair φ ϑ ht c d`. -/
lemma isCyclicFiberPair_def {V : Type*} [Fintype V] {k : ℕ} (φ ϑ : V → Fin k) {t : ℕ}
    (ht : 2 ≤ t) (c d : Fin t ↪ Fin k) :
    IsCyclicFiberPair φ ϑ ht c d = ∀ i : Fin t,
      (fiberFinset φ (c i)).image ϑ = {d i, d ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩} := by rfl

/-- Pointwise characterization of `IsCyclicFiberPair φ ϑ ht c d`. -/
@[simp, grind =] lemma isCyclicFiberPair_iff {V : Type*} [Fintype V] {k : ℕ} {φ ϑ : V → Fin k}
    {t : ℕ} {ht : 2 ≤ t} {c d : Fin t ↪ Fin k} :
    IsCyclicFiberPair φ ϑ ht c d ↔ ∀ i : Fin t,
      (fiberFinset φ (c i)).image ϑ = {d i, d ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩} := by rfl

/-- A color subset $T \subseteq \mathrm{Fin}\,k$ carries a **cyclic fiber structure** for
$(\varphi, \vartheta)$ if $T$ is the image of some $c : \mathrm{Fin}\,t \hookrightarrow
\mathrm{Fin}\,k$ ($t \ge 2$) paired with $d : \mathrm{Fin}\,t \hookrightarrow \mathrm{Fin}\,k$
satisfying `IsCyclicFiberPair φ ϑ ht c d`. -/
def HasCyclicFiberStructure {V : Type*} [Fintype V] {k : ℕ} (φ ϑ : V → Fin k)
    (T : Finset (Fin k)) : Prop :=
  ∃ (t : ℕ) (ht : 2 ≤ t) (c d : Fin t ↪ Fin k), univ.map c = T ∧ IsCyclicFiberPair φ ϑ ht c d

/-- Definitional unfolding of `HasCyclicFiberStructure φ ϑ T`. -/
lemma hasCyclicFiberStructure_def {V : Type*} [Fintype V] {k : ℕ} (φ ϑ : V → Fin k)
    (T : Finset (Fin k)) :
    HasCyclicFiberStructure φ ϑ T = ∃ (t : ℕ) (ht : 2 ≤ t) (c d : Fin t ↪ Fin k),
      univ.map c = T ∧ IsCyclicFiberPair φ ϑ ht c d := by rfl

/-- Existential characterization of `HasCyclicFiberStructure φ ϑ T`. -/
@[grind =] lemma hasCyclicFiberStructure_iff {V : Type*} [Fintype V] {k : ℕ} {φ ϑ : V → Fin k}
    {T : Finset (Fin k)} :
    HasCyclicFiberStructure φ ϑ T ↔ ∃ (t : ℕ) (ht : 2 ≤ t) (c d : Fin t ↪ Fin k),
      univ.map c = T ∧ IsCyclicFiberPair φ ϑ ht c d := by rfl

/-- Cyclic successor $i \mapsto (i + 1) \bmod t$ on $\mathrm{Fin}\,t$ ($t \ge 2$). -/
def cycNext {t : ℕ} (ht : 2 ≤ t) (i : Fin t) : Fin t :=
  ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩

/-- Value of `cycNext ht i` in $\mathbb{N}$. -/
@[simp, grind =] lemma cycNext_val {t : ℕ} (ht : 2 ≤ t) (i : Fin t) :
    (cycNext ht i).1 = (i.1 + 1) % t := by rfl

/-- For $t \ge 2$, `cycNext ht i` has no fixed points. -/
lemma cycNext_ne {t : ℕ} (ht : 2 ≤ t) (i : Fin t) : cycNext ht i ≠ i := by
  intro hEq
  have hv : (i.1 + 1) % t = i.1 := congrArg Fin.val hEq
  by_cases hlt : i.1 + 1 < t
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hi : i.1 + 1 = t := by omega
    rw [hi, Nat.mod_self] at hv; omega

/-- `cycNext` sends $0$ to $1$. -/
@[simp, grind =] lemma cycNext_zero {t : ℕ} (ht : 2 ≤ t) :
    cycNext ht ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext <| by
  change (0 + 1) % t = 1
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

/-- `cycNext` wraps $t - 1$ back to $0$. -/
@[simp, grind =] lemma cycNext_last {t : ℕ} (ht : 2 ≤ t) :
    cycNext ht ⟨t - 1, by omega⟩ = ⟨0, by omega⟩ :=
  Fin.ext <| by change (t - 1 + 1) % t = 0; rw [show t - 1 + 1 = t by omega, Nat.mod_self]

/-- For $m + 1 < t$, `cycNext` increments $\langle m, \dots\rangle$ to
$\langle m + 1, \dots\rangle$. -/
lemma cycNext_mk_of_lt {t m : ℕ} (ht : 2 ≤ t) (hm1 : m + 1 < t) :
    cycNext ht ⟨m, by omega⟩ = ⟨m + 1, hm1⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hm1)

/-- Shifted half-fiber $B_i = \varphi^{-1}(c_i) \cap \vartheta^{-1}(d_{i+1})$. -/
def cycB {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ} (φ ϑ : V → Fin k)
    (ht : 2 ≤ t) (c d : Fin t ↪ Fin k) (i : Fin t) : Finset V :=
  fiberFinset φ (c i) ∩ fiberFinset ϑ (d (cycNext ht i))

/-- Unshifted half-fiber $C_i = \varphi^{-1}(c_i) \cap \vartheta^{-1}(d_i)$. -/
def cycC {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ} (φ ϑ : V → Fin k)
    (c d : Fin t ↪ Fin k) (i : Fin t) : Finset V :=
  fiberFinset φ (c i) ∩ fiberFinset ϑ (d i)

/-- Membership in `cycB φ ϑ ht c d i`. -/
@[simp, grind =] lemma mem_cycB_iff {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ}
    {φ ϑ : V → Fin k} {ht : 2 ≤ t} {c d : Fin t ↪ Fin k} {i : Fin t} {v : V} :
    v ∈ cycB φ ϑ ht c d i ↔ φ v = c i ∧ ϑ v = d (cycNext ht i) := by
  simp [cycB]

/-- Membership in `cycC φ ϑ c d i`. -/
@[simp, grind =] lemma mem_cycC_iff {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ}
    {φ ϑ : V → Fin k} {c d : Fin t ↪ Fin k} {i : Fin t} {v : V} :
    v ∈ cycC φ ϑ c d i ↔ φ v = c i ∧ ϑ v = d i := by
  simp [cycC]

/-- Every half-fiber `cycB` of a cyclic fiber-image pair is nonempty. -/
lemma cycB_nonempty {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ}
    {φ ϑ : V → Fin k} {ht : 2 ≤ t} {c d : Fin t ↪ Fin k}
    (hcyc : IsCyclicFiberPair φ ϑ ht c d) (i : Fin t) : (cycB φ ϑ ht c d i).Nonempty := by
  have hmem : d (cycNext ht i) ∈ (fiberFinset φ (c i)).image ϑ := by
    rw [isCyclicFiberPair_iff.mp hcyc i]; exact mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨v, hv₁, hv₂⟩ := mem_image.mp hmem
  exact ⟨v, mem_cycB_iff.mpr ⟨mem_fiberFinset_iff.mp hv₁, hv₂⟩⟩

/-- Every half-fiber `cycC` of a cyclic fiber-image pair is nonempty. -/
lemma cycC_nonempty {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ}
    {φ ϑ : V → Fin k} {ht : 2 ≤ t} {c d : Fin t ↪ Fin k}
    (hcyc : IsCyclicFiberPair φ ϑ ht c d) (i : Fin t) : (cycC φ ϑ c d i).Nonempty := by
  have hmem : d i ∈ (fiberFinset φ (c i)).image ϑ := by
    rw [isCyclicFiberPair_iff.mp hcyc i]; exact mem_insert_self _ _
  obtain ⟨v, hv₁, hv₂⟩ := mem_image.mp hmem
  exact ⟨v, mem_cycC_iff.mpr ⟨mem_fiberFinset_iff.mp hv₁, hv₂⟩⟩

/-- Decomposition $\varphi^{-1}(c_i) = C_i \cup B_i$ for a cyclic fiber-image pair. -/
lemma cycC_union_cycB_eq_fiberFinset {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ}
    {φ ϑ : V → Fin k} {ht : 2 ≤ t} {c d : Fin t ↪ Fin k}
    (hcyc : IsCyclicFiberPair φ ϑ ht c d) (i : Fin t) :
    cycC φ ϑ c d i ∪ cycB φ ϑ ht c d i = fiberFinset φ (c i) := by
  ext v; simp only [mem_union, mem_cycC_iff, mem_cycB_iff, mem_fiberFinset_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hφv ↦ ?_⟩
  have hmem : ϑ v ∈ ({d i, d (cycNext ht i)} : Finset (Fin k)) := by
    change ϑ v ∈ {d i, d ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩}
    rw [← isCyclicFiberPair_iff.mp hcyc i]
    exact mem_image_of_mem ϑ (mem_fiberFinset_iff.mpr hφv)
  rcases mem_insert.mp hmem with h₁ | h₂
  · exact Or.inl ⟨hφv, h₁⟩
  · exact Or.inr ⟨hφv, mem_singleton.mp h₂⟩

/-- Disjointness of the half-fibers $C_i$ and $B_i$. -/
lemma disjoint_cycC_cycB {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ}
    (φ ϑ : V → Fin k) (ht : 2 ≤ t) (c d : Fin t ↪ Fin k) (i : Fin t) :
    Disjoint (cycC φ ϑ c d i) (cycB φ ϑ ht c d i) := by
  rw [Finset.disjoint_left]; intro v hvC hvB
  have hEq : d i = d (cycNext ht i) := (mem_cycC_iff.mp hvC).2.symm.trans (mem_cycB_iff.mp hvB).2
  exact cycNext_ne ht i (d.injective hEq).symm

/-- Cardinality identity $|C_i| + |B_i| = |\varphi^{-1}(c_i)|$. -/
lemma card_cycC_add_card_cycB {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ}
    {φ ϑ : V → Fin k} {ht : 2 ≤ t} {c d : Fin t ↪ Fin k}
    (hcyc : IsCyclicFiberPair φ ϑ ht c d) (i : Fin t) :
    #(cycC φ ϑ c d i) + #(cycB φ ϑ ht c d i) = #(fiberFinset φ (c i)) := by
  rw [← card_union_of_disjoint (disjoint_cycC_cycB φ ϑ ht c d i),
    cycC_union_cycB_eq_fiberFinset hcyc i]

/-- Cyclic index rotation $i \mapsto (i + s) \bmod t$ on $\mathrm{Fin}\,t$. -/
def cycRot {t : ℕ} (ht : 2 ≤ t) (s : Fin t) : Fin t ≃ Fin t where
  toFun i := ⟨(i.1 + s.1) % t, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.1 + (t - s.1)) % t, Nat.mod_lt _ (by omega)⟩
  left_inv i := Fin.ext <| by
    change ((i.1 + s.1) % t + (t - s.1)) % t = i.1
    rw [Nat.mod_add_mod, show i.1 + s.1 + (t - s.1) = i.1 + t by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv i := Fin.ext <| by
    change ((i.1 + (t - s.1)) % t + s.1) % t = i.1
    rw [Nat.mod_add_mod, show i.1 + (t - s.1) + s.1 = i.1 + t by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

/-- Value of `cycRot ht s i` in $\mathbb{N}$. -/
@[simp, grind =] lemma cycRot_val {t : ℕ} (ht : 2 ≤ t) (s i : Fin t) :
    (cycRot ht s i).1 = (i.1 + s.1) % t := by rfl

/-- Evaluating `cycRot ht s` at $0$ yields $s$. -/
@[simp, grind =] lemma cycRot_zero_apply {t : ℕ} (ht : 2 ≤ t) (s : Fin t) :
    cycRot ht s ⟨0, by omega⟩ = s :=
  Fin.ext <| by change (0 + s.1) % t = s.1; rw [Nat.zero_add, Nat.mod_eq_of_lt s.2]

/-- Rotating by $1$ agrees with `cycNext`. -/
@[simp, grind =] lemma cycRot_one_apply {t : ℕ} (ht : 2 ≤ t) (i : Fin t) :
    cycRot ht ⟨1, by omega⟩ i = cycNext ht i := by rfl

/-- Rotating by `cycNext ht j` sends $t - 1$ to $j$. -/
@[simp, grind =] lemma cycRot_next_apply_last {t : ℕ} (ht : 2 ≤ t) (j : Fin t) :
    cycRot ht (cycNext ht j) ⟨t - 1, by omega⟩ = j := Fin.ext <| by
  change ((t - 1) + (j.1 + 1) % t) % t = j.1
  rw [Nat.add_mod_mod, show t - 1 + (j.1 + 1) = j.1 + t by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt j.2]

/-- `cycNext` is left-inverse to rotation by $t - 1$. -/
@[simp, grind =] lemma cycNext_cycRot_pred {t : ℕ} (ht : 2 ≤ t) (i : Fin t) :
    cycNext ht (cycRot ht ⟨t - 1, by omega⟩ i) = i := Fin.ext <| by
  change ((i.1 + (t - 1)) % t + 1) % t = i.1
  rw [Nat.mod_add_mod, show i.1 + (t - 1) + 1 = i.1 + t by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.2]

/-- Rotating both embeddings of a cyclic fiber-image pair preserves `IsCyclicFiberPair`. -/
lemma isCyclicFiberPair_rot {V : Type*} [Fintype V] {k t : ℕ} {φ ϑ : V → Fin k}
    {ht : 2 ≤ t} {c d : Fin t ↪ Fin k} (hcyc : IsCyclicFiberPair φ ϑ ht c d) (s : Fin t) :
    IsCyclicFiberPair φ ϑ ht ((cycRot ht s).toEmbedding.trans c)
      ((cycRot ht s).toEmbedding.trans d) := by
  rw [isCyclicFiberPair_iff]; intro i
  have hstep : (cycRot ht s) ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩ =
      ⟨(((cycRot ht s i).1) + 1) % t, Nat.mod_lt _ (by omega)⟩ := Fin.ext <| by
    change ((i.1 + 1) % t + s.1) % t = ((i.1 + s.1) % t + 1) % t
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show i.1 + 1 + s.1 = i.1 + s.1 + 1 by omega]
  simpa [Function.Embedding.trans_apply, hstep] using isCyclicFiberPair_iff.mp hcyc (cycRot ht s i)

private lemma cycFlipC_invol {t : ℕ} (ht : 2 ≤ t) (i : Fin t) :
    (t + 1 - (t + 1 - i.1) % t) % t = i.1 := by
  rcases i with ⟨i, hi⟩
  by_cases h0 : i = 0
  · subst h0; rw [Nat.sub_zero, show (t + 1) % t = 1 % t by rw [Nat.add_mod_left],
      Nat.mod_eq_of_lt (by omega : 1 < t), show t + 1 - 1 = t by omega, Nat.mod_self]
  · by_cases h1 : i = 1
    · subst h1; rw [show t + 1 - 1 = t by omega, Nat.mod_self, Nat.sub_zero,
        show (t + 1) % t = 1 % t by rw [Nat.add_mod_left], Nat.mod_eq_of_lt (by omega : 1 < t)]
    · rw [Nat.mod_eq_of_lt (by omega : t + 1 - i < t),
        show t + 1 - (t + 1 - i) = i by omega, Nat.mod_eq_of_lt hi]

/-- Order-reversing involution $i \mapsto (t + 1 - i) \bmod t$ on $\mathrm{Fin}\,t$
($0 \leftrightarrow 1$). -/
def cycFlipC {t : ℕ} (ht : 2 ≤ t) : Fin t ≃ Fin t where
  toFun i := ⟨(t + 1 - i.1) % t, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(t + 1 - i.1) % t, Nat.mod_lt _ (by omega)⟩
  left_inv i := Fin.ext (cycFlipC_invol ht i)
  right_inv i := Fin.ext (cycFlipC_invol ht i)

/-- `cycFlipC` is self-inverse as an equivalence. -/
@[simp, grind =] lemma cycFlipC_symm {t : ℕ} (ht : 2 ≤ t) :
    (cycFlipC ht).symm = cycFlipC ht := by rfl

/-- Applying `cycFlipC` twice is the identity. -/
@[simp, grind =] lemma cycFlipC_apply_self {t : ℕ} (ht : 2 ≤ t) (i : Fin t) :
    cycFlipC ht (cycFlipC ht i) = i := (cycFlipC ht).left_inv i

/-- `cycFlipC` sends $0$ to $1$. -/
@[simp, grind =] lemma cycFlipC_zero {t : ℕ} (ht : 2 ≤ t) :
    cycFlipC ht ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext <| by
  change (t + 1 - 0) % t = 1; rw [Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- `cycFlipC` sends $1$ to $0$. -/
@[simp, grind =] lemma cycFlipC_one {t : ℕ} (ht : 2 ≤ t) :
    cycFlipC ht ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext <| by
  change (t + 1 - 1) % t = 0; rw [show t + 1 - 1 = t by omega, Nat.mod_self]

/-- Companion $\vartheta$-index reflection $i \mapsto \text{`cycNext`}(\text{`cycFlipC`}\,i)$ on
$\mathrm{Fin}\,t$. -/
def cycFlipD {t : ℕ} (ht : 2 ≤ t) : Fin t ≃ Fin t :=
  (cycFlipC ht).trans (cycRot ht ⟨1, by omega⟩)

/-- Explicit formula `cycFlipD ht i = cycNext ht (cycFlipC ht i)`. -/
lemma cycFlipD_apply {t : ℕ} (ht : 2 ≤ t) (i : Fin t) :
    cycFlipD ht i = cycNext ht (cycFlipC ht i) := by rfl

/-- Compatibility identity `cycFlipD ht (cycNext ht i) = cycFlipC ht i`. -/
lemma cycFlipD_next_eq_cycFlipC {t : ℕ} (ht : 2 ≤ t) (i : Fin t) :
    cycFlipD ht (cycNext ht i) = cycFlipC ht i := Fin.ext <| by
  change ((t + 1 - (i.1 + 1) % t) % t + 1) % t = (t + 1 - i.1) % t
  rw [Nat.mod_add_mod]
  rcases i with ⟨i, hi⟩
  by_cases hlast : i + 1 = t
  · rw [hlast, Nat.mod_self, Nat.sub_zero,
      show t + 1 - i = 2 by omega, show t + 1 + 1 = t + 2 by omega, Nat.add_mod_left]
  · rw [Nat.mod_eq_of_lt (by omega : i + 1 < t), show t + 1 - (i + 1) + 1 = t + 1 - i by omega]

/-- Reversing cycle orientation swaps $B$ and $C$ while preserving `IsCyclicFiberPair`. -/
lemma isCyclicFiberPair_flip {V : Type*} [Fintype V] {k t : ℕ} {φ ϑ : V → Fin k}
    {ht : 2 ≤ t} {c d : Fin t ↪ Fin k} (hcyc : IsCyclicFiberPair φ ϑ ht c d) :
    IsCyclicFiberPair φ ϑ ht ((cycFlipC ht).toEmbedding.trans c)
      ((cycFlipD ht).toEmbedding.trans d) := by
  rw [isCyclicFiberPair_iff]; intro i
  have h1 : cycFlipD ht i = cycNext ht (cycFlipC ht i) := rfl
  have h2 : cycFlipD ht ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩ = cycFlipC ht i :=
    cycFlipD_next_eq_cycFlipC ht i
  change (fiberFinset φ (c (cycFlipC ht i))).image ϑ =
    {d (cycFlipD ht i), d (cycFlipD ht ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩)}
  rw [h1, h2, pair_comm]
  exact isCyclicFiberPair_iff.mp hcyc (cycFlipC ht i)

/-- Effect of `cycRot` on `cycC`. -/
lemma cycC_rot {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ} (φ ϑ : V → Fin k)
    (ht : 2 ≤ t) (c d : Fin t ↪ Fin k) (s i : Fin t) :
    cycC φ ϑ ((cycRot ht s).toEmbedding.trans c) ((cycRot ht s).toEmbedding.trans d) i =
      cycC φ ϑ c d (cycRot ht s i) := by rfl

/-- Effect of `cycRot` on `cycB`. -/
lemma cycB_rot {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ} (φ ϑ : V → Fin k)
    (ht : 2 ≤ t) (c d : Fin t ↪ Fin k) (s i : Fin t) :
    cycB φ ϑ ht ((cycRot ht s).toEmbedding.trans c) ((cycRot ht s).toEmbedding.trans d) i =
      cycB φ ϑ ht c d (cycRot ht s i) := by
  have hstep : cycRot ht s (cycNext ht i) = cycNext ht (cycRot ht s i) := Fin.ext <| by
    change ((i.1 + 1) % t + s.1) % t = ((i.1 + s.1) % t + 1) % t
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show i.1 + 1 + s.1 = i.1 + s.1 + 1 by omega]
  simp [cycB, hstep]

/-- Under cycle orientation reversal, `cycC` becomes `cycB ∘ cycFlipC`. -/
lemma cycC_flip {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ} (φ ϑ : V → Fin k)
    (ht : 2 ≤ t) (c d : Fin t ↪ Fin k) (i : Fin t) :
    cycC φ ϑ ((cycFlipC ht).toEmbedding.trans c) ((cycFlipD ht).toEmbedding.trans d) i =
      cycB φ ϑ ht c d (cycFlipC ht i) := by rfl

/-- Under cycle orientation reversal, `cycB` becomes `cycC ∘ cycFlipC`. -/
lemma cycB_flip {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ} (φ ϑ : V → Fin k)
    (ht : 2 ≤ t) (c d : Fin t ↪ Fin k) (i : Fin t) :
    cycB φ ϑ ht ((cycFlipC ht).toEmbedding.trans c) ((cycFlipD ht).toEmbedding.trans d) i =
      cycC φ ϑ c d (cycFlipC ht i) := by
  simp [cycB, cycC, cycFlipD_next_eq_cycFlipC ht i]

/-- Subset-averaging inequality: if $T, U \subseteq K$ with $|T| \le |U|$ and every $b \in T$ has
$f(b) \le f(a)$ for all $a \in K \setminus T$, then $|U| \sum_{b \in T} f(b) \le |T| \sum_{u \in U}
f(u)$. -/
lemma card_mul_sum_le_of_le_sdiff {α : Type*} [DecidableEq α] {K T U : Finset α}
    (hUK : U ⊆ K) (hTU : #T ≤ #U) {f : α → ℕ}
    (hdom : ∀ b ∈ T, ∀ a ∈ K \ T, f b ≤ f a) :
    #U * ∑ b ∈ T, f b ≤ #T * ∑ u ∈ U, f u := by
  by_cases hTne : T.Nonempty
  · obtain ⟨b₀, hb₀, hb₀_max⟩ := exists_max_image T f hTne
    let M : ℤ := (f b₀ : ℤ)
    have hle_M : ∀ b ∈ T, (f b : ℤ) - M ≤ 0 := fun b hb ↦
      sub_nonpos.mpr (Int.ofNat_le.mpr (hb₀_max b hb))
    have hge_M : ∀ u ∈ U \ T, 0 ≤ (f u : ℤ) - M := fun u hu ↦ by
      have huK : u ∈ K \ T := mem_sdiff.mpr ⟨hUK (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2⟩
      exact sub_nonneg.mpr (Int.ofNat_le.mpr (hdom b₀ hb₀ u huK))
    have hdisjT : Disjoint (T ∩ U) (T \ U) :=
      Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ (mem_sdiff.mp hx₂).2 (mem_inter.mp hx₁).2
    have hdisjU : Disjoint (T ∩ U) (U \ T) :=
      Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ (mem_sdiff.mp hx₂).2 (mem_inter.mp hx₁).1
    have hsplitT : ∑ b ∈ T, ((f b : ℤ) - M) =
        ∑ b ∈ T ∩ U, ((f b : ℤ) - M) + ∑ b ∈ T \ U, ((f b : ℤ) - M) := by
      rw [← sum_union hdisjT, show T ∩ U ∪ T \ U = T by ext x; simp]
    have hsplitU : ∑ u ∈ U, ((f u : ℤ) - M) =
        ∑ u ∈ T ∩ U, ((f u : ℤ) - M) + ∑ u ∈ U \ T, ((f u : ℤ) - M) := by
      rw [← sum_union hdisjU, show T ∩ U ∪ U \ T = U by ext x; simp; tauto]
    have hneg_inter : ∑ u ∈ T ∩ U, ((f u : ℤ) - M) ≤ 0 :=
      sum_nonpos fun u hu ↦ hle_M u (mem_inter.mp hu).1
    have hneg_sdiff : ∑ b ∈ T \ U, ((f b : ℤ) - M) ≤ 0 :=
      sum_nonpos fun b hb ↦ hle_M b (mem_sdiff.mp hb).1
    have hpos_sdiff : 0 ≤ ∑ u ∈ U \ T, ((f u : ℤ) - M) := sum_nonneg hge_M
    have hTU_int : (#T : ℤ) ≤ (#U : ℤ) := by exact_mod_cast hTU
    have hT_nonneg : (0 : ℤ) ≤ (#T : ℤ) := Nat.cast_nonneg _
    have hU_nonneg : (0 : ℤ) ≤ (#U : ℤ) := Nat.cast_nonneg _
    have hchain : (#U : ℤ) * ∑ b ∈ T, ((f b : ℤ) - M) ≤
        (#T : ℤ) * ∑ u ∈ U, ((f u : ℤ) - M) := by
      calc (#U : ℤ) * ∑ b ∈ T, ((f b : ℤ) - M)
          ≤ (#U : ℤ) * ∑ u ∈ T ∩ U, ((f u : ℤ) - M) :=
            mul_le_mul_of_nonneg_left (by linarith) hU_nonneg
        _ ≤ (#T : ℤ) * ∑ u ∈ T ∩ U, ((f u : ℤ) - M) :=
            mul_le_mul_of_nonpos_right hTU_int hneg_inter
        _ ≤ (#T : ℤ) * ∑ u ∈ U, ((f u : ℤ) - M) :=
            mul_le_mul_of_nonneg_left (by linarith) hT_nonneg
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at hchain
    have hfinal : ((#U * ∑ b ∈ T, f b : ℕ) : ℤ) ≤ ((#T * ∑ u ∈ U, f u : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hfinal
  · rw [not_nonempty_iff_eq_empty.mp hTne, card_empty, sum_empty, mul_zero, zero_mul]

/-- Subset dominance lemma: if $I \subseteq E_K$, $\#I = m - 1$,
$\#E_K \le m \le \#(K \setminus J)$, and every $q \in K \setminus E_K$ dominates every
$b \in E_K$, there exists an $(m - 1)$-subset $Q \subseteq K \setminus J$ with
$\sum_{b \in I} f(b) \le \sum_{q \in Q} f(q)$. -/
lemma exists_subset_sum_ge_of_dom {α : Type*} [DecidableEq α] {K E_K I J : Finset α}
    {m : ℕ} (hm : 1 ≤ m) (hI_EK : I ⊆ E_K) (hI_card : #I = m - 1)
    (hEK_card : #E_K ≤ m) (hm_KJ : m ≤ #(K \ J)) {f : α → ℕ}
    (hdom : ∀ q ∈ K \ E_K, ∀ b ∈ E_K, f b ≤ f q) :
    ∃ Q ⊆ K \ J, #Q = m - 1 ∧ ∑ b ∈ I, f b ≤ ∑ q ∈ Q, f q := by
  obtain ⟨Q₀, hQ₀_sub, hQ₀_card⟩ := exists_subset_card_eq hm_KJ
  have hex_x : ∃ x ∈ Q₀, (Q₀.erase x) \ I ⊆ K \ E_K := by
    by_cases hne : ((Q₀ ∩ E_K) \ I).Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hx_Q₀ : x ∈ Q₀ := (mem_inter.mp (mem_sdiff.mp hx).1).1
      have hx_EK_I : x ∈ E_K \ I :=
        mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2, (mem_sdiff.mp hx).2⟩
      have hcard_le1 : #(E_K \ I) ≤ 1 := by rw [card_sdiff_of_subset hI_EK, hI_card]; omega
      refine ⟨x, hx_Q₀, fun q hq ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp (hQ₀_sub (mem_erase.mp
        (mem_sdiff.mp hq).1).2)).1, fun hq_EK ↦ ?_⟩⟩
      have hq_eq_x := Finset.card_le_one_iff.mp hcard_le1
        (mem_sdiff.mpr ⟨hq_EK, (mem_sdiff.mp hq).2⟩) hx_EK_I
      exact (mem_erase.mp (mem_sdiff.mp hq).1).1 hq_eq_x
    · rw [not_nonempty_iff_eq_empty] at hne
      have hQ₀_sdiff : (Q₀ \ I).Nonempty := card_pos.mp (by
        have := card_sdiff_add_card_inter Q₀ I
        have : #(Q₀ ∩ I) ≤ m - 1 := (card_le_card inter_subset_right).trans_eq hI_card
        omega)
      obtain ⟨x, hx⟩ := hQ₀_sdiff
      refine ⟨x, (mem_sdiff.mp hx).1, fun q hq ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp (hQ₀_sub
        (mem_erase.mp (mem_sdiff.mp hq).1).2)).1, fun hq_EK ↦ ?_⟩⟩
      have hmem : q ∈ (Q₀ ∩ E_K) \ I := mem_sdiff.mpr
        ⟨mem_inter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hq).1).2, hq_EK⟩, (mem_sdiff.mp hq).2⟩
      rw [hne] at hmem; exact notMem_empty q hmem
  obtain ⟨x, hx_Q₀, hQ_sdiff_dom⟩ := hex_x
  let Q := Q₀.erase x
  have hQ_card : #Q = m - 1 := by rw [card_erase_of_mem hx_Q₀, hQ₀_card]
  refine ⟨Q, (erase_subset x Q₀).trans hQ₀_sub, hQ_card, ?_⟩
  have hdisjI : Disjoint (Q ∩ I) (I \ Q) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).1
  have hdisjQ : Disjoint (Q ∩ I) (Q \ I) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).2
  have hunionI : Q ∩ I ∪ I \ Q = I := by ext y; simp; tauto
  have hunionQ : Q ∩ I ∪ Q \ I = Q := by ext y; simp
  have hcard_eq : #(I \ Q) = #(Q \ I) := by
    have c1 := congrArg Finset.card hunionI; have c2 := congrArg Finset.card hunionQ
    rw [card_union_of_disjoint hdisjI, hI_card] at c1
    rw [card_union_of_disjoint hdisjQ, hQ_card] at c2
    omega
  conv_lhs => rw [← hunionI]
  conv_rhs => rw [← hunionQ]
  rw [sum_union hdisjI, sum_union hdisjQ]
  refine Nat.add_le_add_left ?_ _
  by_cases hIQ_ne : (I \ Q).Nonempty
  · obtain ⟨b₀, hb₀, hb₀_max⟩ := exists_max_image (I \ Q) f hIQ_ne
    calc ∑ b ∈ I \ Q, f b
        ≤ ∑ _b ∈ I \ Q, f b₀ := sum_le_sum fun b hb ↦ hb₀_max b hb
      _ = ∑ _q ∈ Q \ I, f b₀ := by rw [sum_const, sum_const, hcard_eq]
      _ ≤ ∑ q ∈ Q \ I, f q := sum_le_sum fun q hq ↦
          hdom q (hQ_sdiff_dom hq) b₀ (hI_EK (mem_sdiff.mp hb₀).1)
  · rw [not_nonempty_iff_eq_empty.mp hIQ_ne, sum_empty]; exact Nat.zero_le _

end CyclicPredicate

/-! ### 2. Counterexample to the literal statement and repaired cyclic structure theorems -/

section CyclicStructure

/-- Counterexample on $K_{2,2,2}^{(3)}$ (`completePartite3_222`) showing the necessity of
$\vartheta \not\cong \varphi$ in the cyclic fiber structure existence theorem: taking
$\varphi = \vartheta = \text{`completePartite3_222_coloring`}$ satisfies every standing and local
hypothesis while every color fiber has singleton $\vartheta$-image, so no cyclic fiber structure of
size $t \ge 2$ exists. -/
theorem cyclic_structure_literal_counterexample :
    (2 ≤ 3 ∧ 3 ≤ 3 ∧ 3 ≤ Fintype.card (Fin 6)) ∧
      completePartite3_222.IsKPartite 3 ∧
      HasNoIsolatedVertices completePartite3_222 ∧
      mainCodegreeThresholdVal 3 3 * (Fintype.card (Fin 6) : ℝ) <
        (completePartite3_222.minPosCodegree : ℝ) ∧
      completePartite3_222.IsHom (complete 3 (Fin 3)) completePartite3_222_coloring ∧
      (∀ i : Fin 3,
        #((fiberFinset completePartite3_222_coloring i).image completePartite3_222_coloring) ≤ 2) ∧
      ¬ ∃ T : Finset (Fin 3),
        HasCyclicFiberStructure completePartite3_222_coloring completePartite3_222_coloring T := by
  refine ⟨⟨by omega, by omega, by simp⟩, isKPartite_completePartite3_222,
    hasNoIsolatedVertices_completePartite3_222, ?_, isHom_completePartite3_222_coloring, ?_, ?_⟩
  · rw [mainCodegreeThresholdVal_eq_left (by omega) (by norm_num),
      minPosCodegree_completePartite3_222, Fintype.card_fin]
    norm_num
  · intro i
    have hsub : (fiberFinset completePartite3_222_coloring i).image
        completePartite3_222_coloring ⊆ {i} := by
      intro x hx; rcases mem_image.mp hx with ⟨v, hv, rfl⟩
      exact mem_singleton.mpr (mem_fiberFinset_iff.mp hv)
    exact (card_le_card hsub).trans (by simp)
  · rintro ⟨T, t, ht, c, d, _, hcyc⟩
    have himg := isCyclicFiberPair_iff.mp hcyc ⟨0, by omega⟩
    have hsub : (fiberFinset completePartite3_222_coloring (c ⟨0, by omega⟩)).image
        completePartite3_222_coloring ⊆ {c ⟨0, by omega⟩} := by
      intro x hx; rcases mem_image.mp hx with ⟨v, hv, rfl⟩
      exact mem_singleton.mpr (mem_fiberFinset_iff.mp hv)
    have hle1 : #((fiberFinset completePartite3_222_coloring (c ⟨0, by omega⟩)).image
        completePartite3_222_coloring) ≤ 1 := (card_le_card hsub).trans (card_singleton _).le
    have hpair : #({d ⟨0, by omega⟩, d ⟨(0 + 1) % t, Nat.mod_lt _ (by omega)⟩} :
        Finset (Fin 3)) = 2 := by
      refine card_pair fun hEq ↦ ?_
      have hidx := congrArg Fin.val (d.injective hEq)
      dsimp at hidx
      rw [Nat.mod_eq_of_lt (by omega : 1 < t)] at hidx
      omega
    rw [himg, hpair] at hle1
    omega

/-- Next-step lemma on $2$-color fibers: if $|\vartheta(\varphi^{-1}(i))| = 2$ and
$p \in \vartheta(\varphi^{-1}(i))$, let $q \ne p$ be the other color in
$\vartheta(\varphi^{-1}(i))$; then there exists $j \ne i$ with
$q \in \vartheta(\varphi^{-1}(j))$ and $|\vartheta(\varphi^{-1}(j))| = 2$. -/
private lemma exists_next_two_color_fiber {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    (hle2 : ∀ c : Fin k, #((fiberFinset φ c).image ϑ) ≤ 2) {i p : Fin k}
    (hi : #((fiberFinset φ i).image ϑ) = 2) (hp : p ∈ (fiberFinset φ i).image ϑ) :
    ∃ q j : Fin k, q ≠ p ∧ (fiberFinset φ i).image ϑ = {p, q} ∧ j ≠ i ∧
      #((fiberFinset φ j).image ϑ) = 2 ∧ q ∈ (fiberFinset φ j).image ϑ := by
  have hcard_er : #(((fiberFinset φ i).image ϑ).erase p) = 1 := by
    rw [card_erase_of_mem hp, hi]
  obtain ⟨q, hq_eq⟩ := card_eq_one.mp hcard_er
  have hq_mem_er : q ∈ ((fiberFinset φ i).image ϑ).erase p := hq_eq ▸ mem_singleton_self q
  have hqp : q ≠ p := (mem_erase.mp hq_mem_er).1
  have hq_mem : q ∈ (fiberFinset φ i).image ϑ := (mem_erase.mp hq_mem_er).2
  have himg_eq : (fiberFinset φ i).image ϑ = {p, q} := by
    rw [← insert_erase hp, hq_eq]
  obtain ⟨v, hv_i, hv_p⟩ := mem_image.mp hp
  obtain ⟨e, he, hv_e, hq_e, _, _, _⟩ := prelim_B_pair_ordered hr hrk hkV hno hdeg hϑ
    (mem_fiberFinset_iff.mpr hv_p) (mem_erase.mpr ⟨hqp, mem_univ q⟩)
  obtain ⟨u, hu_e, hu_q⟩ := mem_image.mp hq_e
  have huv_ne : u ≠ v := fun hEq ↦ hqp (hu_q ▸ hEq ▸ hv_p)
  let j : Fin k := φ u
  have hji : j ≠ i := fun hEq ↦
    huv_ne (hφ.injOn he hu_e hv_e (hEq.trans (mem_fiberFinset_iff.mp hv_i).symm))
  have hq_j : q ∈ (fiberFinset φ j).image ϑ :=
    mem_image.mpr ⟨u, mem_fiberFinset_iff.mpr rfl, hu_q⟩
  obtain ⟨w, hw_i, hw_q⟩ := mem_image.mp hq_mem
  obtain ⟨e', he', hw_e', hj_e', _, _, _⟩ := prelim_B_pair_ordered hr hrk hkV hno hdeg hφ
    hw_i (mem_erase.mpr ⟨hji, mem_univ j⟩)
  obtain ⟨z, hz_e', hz_j⟩ := mem_image.mp hj_e'
  have hzw_ne : z ≠ w := fun hEq ↦ hji (hz_j ▸ hEq ▸ mem_fiberFinset_iff.mp hw_i)
  have hϑz_ne : ϑ z ≠ q := fun hEq ↦ hzw_ne (hϑ.injOn he' hz_e' hw_e' (hEq.trans hw_q.symm))
  have hϑz_j : ϑ z ∈ (fiberFinset φ j).image ϑ :=
    mem_image_of_mem ϑ (mem_fiberFinset_iff.mpr hz_j)
  have hge2 : 2 ≤ #((fiberFinset φ j).image ϑ) := by
    have hsub : ({q, ϑ z} : Finset (Fin k)) ⊆ (fiberFinset φ j).image ϑ := fun x hx ↦
      (mem_insert.mp hx).elim (· ▸ hq_j) (fun hx' ↦ mem_singleton.mp hx' ▸ hϑz_j)
    exact (card_pair hϑz_ne.symm).symm.trans_le (card_le_card hsub)
  exact ⟨q, j, hqp, himg_eq, hji, le_antisymm (hle2 j) hge2, hq_j⟩

/-- Existence of a cyclic fiber-image pair (repaired with $\vartheta \not\cong \varphi$): under the
standing assumptions, if $|\vartheta(\varphi^{-1}(i))| \le 2$ for every $i \in \mathrm{Fin}\,k$ and
$\vartheta$ is not equivalent to $\varphi$, there exist $t \ge 2$ and embeddings
$c, d : \mathrm{Fin}\,t \hookrightarrow \mathrm{Fin}\,k$ satisfying
`IsCyclicFiberPair φ ϑ ht c d`. -/
theorem cyclic_structure_exists_pair {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    (hle2 : ∀ i : Fin k, #((fiberFinset φ i).image ϑ) ≤ 2)
    (hneq : ¬ HomEquiv H (complete r (Fin k)) ϑ φ) :
    ∃ (t : ℕ) (ht : 2 ≤ t) (c d : Fin t ↪ Fin k), IsCyclicFiberPair φ ϑ ht c d := by
  classical
  have hφ_surj : Function.Surjective φ := prelim_A_surjective hr hrk hkV hno hdeg hφ
  have hϑ_surj : Function.Surjective ϑ := prelim_A_surjective hr hrk hkV hno hdeg hϑ
  have hex_two : ∃ i₀ : Fin k, #((fiberFinset φ i₀).image ϑ) = 2 := by
    by_contra hall_not
    push Not at hall_not
    have hle1 : ∀ i : Fin k, #((fiberFinset φ i).image ϑ) ≤ 1 := fun i ↦ by
      have := hle2 i; have := hall_not i; omega
    have hrefine : ∀ u v : V, φ u = φ v → ϑ u = ϑ v := fun u v hEq ↦
      Finset.card_le_one_iff.mp (hle1 (φ v))
        (mem_image_of_mem ϑ (mem_fiberFinset_iff.mpr hEq))
        (mem_image_of_mem ϑ (mem_fiberFinset_iff.mpr rfl))
    choose g hg using hφ_surj
    let η : Fin k → Fin k := fun c ↦ ϑ (g c)
    have hcomp : η ∘ φ = ϑ := funext fun v ↦ hrefine (g (φ v)) v (hg (φ v))
    have hη_surj : Function.Surjective η := fun c ↦
      let ⟨v, hv⟩ := hϑ_surj c
      ⟨φ v, (congrFun hcomp v).trans hv⟩
    have hη_aut : IsAut (complete r (Fin k)) η := isAut_complete_iff_bijective.mpr
      ⟨Finite.injective_iff_surjective.mpr hη_surj, hη_surj⟩
    exact hneq (HomEquiv.symm (homEquiv_iff.mpr ⟨η, hη_aut, hcomp⟩))
  obtain ⟨i₀, hi₀⟩ := hex_two
  obtain ⟨p₀, hp₀⟩ := card_pos.mp (by rw [hi₀]; omega)
  let State := {x : Fin k × Fin k //
    #((fiberFinset φ x.1).image ϑ) = 2 ∧ x.2 ∈ (fiberFinset φ x.1).image ϑ}
  have hnext : ∀ s : State, ∃ s' : State,
      s'.1.2 ≠ s.1.2 ∧ (fiberFinset φ s.1.1).image ϑ = {s.1.2, s'.1.2} ∧ s'.1.1 ≠ s.1.1 := by
    rintro ⟨⟨i, p⟩, hi, hp⟩
    obtain ⟨q, j, hqp, himg, hji, hj2, hqj⟩ :=
      exists_next_two_color_fiber hr hrk hkV hno hdeg hφ hϑ hle2 hi hp
    exact ⟨⟨(j, q), hj2, hqj⟩, hqp, himg, hji⟩
  choose step hstep_col_ne hstep_img hstep_idx_ne using hnext
  let seq : ℕ → State := fun m ↦ step^[m] ⟨(i₀, p₀), hi₀, hp₀⟩
  have hseq_succ : ∀ m : ℕ, seq (m + 1) = step (seq m) := fun m ↦
    Function.iterate_succ_apply' step m _
  have hex_rep : ∃ b : ℕ, 1 ≤ b ∧ ∃ a < b, (seq a).1.2 = (seq b).1.2 := by
    obtain ⟨m₁, m₂, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun m : Fin (k + 1) ↦ (seq m.1).1.2) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨m₂.1, by omega, m₁.1, hlt, hEq⟩
    · exact ⟨m₁.1, by omega, m₂.1, hgt, hEq.symm⟩
  let b : ℕ := Nat.find hex_rep
  obtain ⟨hb1, a, hab, hcol_ab⟩ := Nat.find_spec hex_rep
  have hcol_inj : ∀ x y : ℕ, x < y → y < b → (seq x).1.2 ≠ (seq y).1.2 := fun x y hxy hyb hEq ↦
    Nat.find_min hex_rep hyb ⟨by omega, x, hxy, hEq⟩
  have hba_ne1 : b ≠ a + 1 := fun hEq ↦ by
    have hb_eq : (seq b).1.2 = (step (seq a)).1.2 := by
      rw [← hseq_succ a]; exact congrArg (fun n ↦ (seq n).1.2) hEq
    exact hstep_col_ne (seq a) (hcol_ab.trans hb_eq).symm
  let t : ℕ := b - a
  have ht : 2 ≤ t := by omega
  let d_fn : Fin t → Fin k := fun m ↦ (seq (a + m.1)).1.2
  have hd_inj : Function.Injective d_fn := fun m₁ m₂ hEq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hcol_inj (a + m₁.1) (a + m₂.1) (by omega) (by omega) hEq
    · exact hcol_inj (a + m₂.1) (a + m₁.1) (by omega) (by omega) hEq.symm
  let d : Fin t ↪ Fin k := ⟨d_fn, hd_inj⟩
  let c_fn : Fin t → Fin k := fun m ↦ (seq (a + m.1)).1.1
  have hcyc_fn : ∀ m : Fin t, (fiberFinset φ (c_fn m)).image ϑ =
      {d m, d ⟨(m.1 + 1) % t, Nat.mod_lt _ (by omega)⟩} := fun m ↦ by
    have himg := hstep_img (seq (a + m.1))
    rw [← hseq_succ (a + m.1), show a + m.1 + 1 = a + (m.1 + 1) by omega] at himg
    by_cases hlast : m.1 + 1 = t
    · have hab_eq : a + (m.1 + 1) = b := by omega
      have hmod0 : (m.1 + 1) % t = 0 := by rw [hlast, Nat.mod_self]
      have hd0 : (seq b).1.2 = d ⟨(m.1 + 1) % t, Nat.mod_lt _ (by omega)⟩ := by
        rw [← hcol_ab]; exact congrArg (fun u ↦ (seq (a + u)).1.2) hmod0.symm
      simpa [c_fn, d, d_fn, hab_eq, hd0] using himg
    · have hlt : m.1 + 1 < t := by omega
      have hmod : (m.1 + 1) % t = m.1 + 1 := Nat.mod_eq_of_lt hlt
      have hdm : d ⟨(m.1 + 1) % t, Nat.mod_lt _ (by omega)⟩ = (seq (a + (m.1 + 1))).1.2 := by
        simp [d, d_fn, hmod]
      simpa [c_fn, d, d_fn, hdm] using himg
  have hc_inj : Function.Injective c_fn := fun m₁ m₂ hEq ↦ by
    by_contra hne
    have hpair_eq : ({d m₁, d ⟨(m₁.1 + 1) % t, Nat.mod_lt _ (by omega)⟩} : Finset (Fin k)) =
        {d m₂, d ⟨(m₂.1 + 1) % t, Nat.mod_lt _ (by omega)⟩} := by
      rw [← hcyc_fn m₁, ← hcyc_fn m₂, hEq]
    have hm1_mem : d m₁ ∈ ({d m₂, d ⟨(m₂.1 + 1) % t, Nat.mod_lt _ (by omega)⟩} :
        Finset (Fin k)) := hpair_eq ▸ mem_insert_self _ _
    have hm2_mem : d m₂ ∈ ({d m₁, d ⟨(m₁.1 + 1) % t, Nat.mod_lt _ (by omega)⟩} :
        Finset (Fin k)) := hpair_eq.symm ▸ mem_insert_self _ _
    have hm1_eq : m₁.1 = (m₂.1 + 1) % t := by
      rcases mem_insert.mp hm1_mem with h₁ | h₂
      · exact absurd (d.injective h₁) hne
      · exact congrArg Fin.val (d.injective (mem_singleton.mp h₂))
    have hm2_eq : m₂.1 = (m₁.1 + 1) % t := by
      rcases mem_insert.mp hm2_mem with h₁ | h₂
      · exact absurd (d.injective h₁).symm hne
      · exact congrArg Fin.val (d.injective (mem_singleton.mp h₂))
    have ht2 : t = 2 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · rw [Nat.mod_eq_of_lt (by omega : m₁.1 + 1 < t)] at hm2_eq
        have : m₂.1 + 1 = t := by
          by_contra hnot
          rw [Nat.mod_eq_of_lt (by omega : m₂.1 + 1 < t)] at hm1_eq; omega
        rw [this, Nat.mod_self] at hm1_eq; omega
      · rw [Nat.mod_eq_of_lt (by omega : m₂.1 + 1 < t)] at hm1_eq
        have : m₁.1 + 1 = t := by
          by_contra hnot
          rw [Nat.mod_eq_of_lt (by omega : m₁.1 + 1 < t)] at hm2_eq; omega
        rw [this, Nat.mod_self] at hm2_eq; omega
    have hstep_ne := hstep_idx_ne (seq a)
    rw [← hseq_succ a] at hstep_ne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hm1_0 : m₁.1 = 0 := by omega
      have hm2_1 : m₂.1 = 1 := by omega
      exact hstep_ne (by simpa [c_fn, hm1_0, hm2_1] using hEq.symm)
    · have hm2_0 : m₂.1 = 0 := by omega
      have hm1_1 : m₁.1 = 1 := by omega
      exact hstep_ne (by simpa [c_fn, hm1_1, hm2_0] using hEq)
  exact ⟨t, ht, ⟨c_fn, hc_inj⟩, d, isCyclicFiberPair_iff.mpr hcyc_fn⟩

/-- Repaired cyclic fiber structure existence theorem: under the standing assumptions, if
$|\vartheta(\varphi^{-1}(i))| \le 2$ for all $i \in \mathrm{Fin}\,k$ and $\vartheta \not\cong
\varphi$, there exists a color subset $T \subseteq \mathrm{Fin}\,k$ satisfying
`HasCyclicFiberStructure φ ϑ T`. -/
theorem cyclic_structure_exists {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    (hle2 : ∀ i : Fin k, #((fiberFinset φ i).image ϑ) ≤ 2)
    (hneq : ¬ HomEquiv H (complete r (Fin k)) ϑ φ) :
    ∃ T : Finset (Fin k), HasCyclicFiberStructure φ ϑ T := by
  obtain ⟨t, ht, c, d, hcyc⟩ :=
    cyclic_structure_exists_pair hr hrk hkV hno hdeg hφ hϑ hle2 hneq
  exact ⟨univ.map c, hasCyclicFiberStructure_iff.mpr ⟨t, ht, c, d, rfl, hcyc⟩⟩

/-- Every cyclic fiber-image pair under the standing assumptions has cycle length $t \ge 3$
(no $2$-cycle can occur). -/
theorem IsCyclicFiberPair.three_le {r k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {ht : 2 ≤ t} {c d : Fin t ↪ Fin k} (hcyc : IsCyclicFiberPair φ ϑ ht c d) :
    3 ≤ t := by
  by_contra hlt3
  have ht2 : t = 2 := by omega
  subst ht2
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have htot : ∑ j : Fin k, #(fiberFinset φ j) = Fintype.card V := by
    rw [← card_filter_mem_eq_sum_card_fiberFinset, filter_true_of_mem fun _ _ ↦ mem_univ _,
      card_univ]
  let X : Fin 2 × Fin 2 → Finset V := fun p ↦ fiberFinset φ (c p.1) ∩ fiberFinset ϑ (d p.2)
  have himg_eq : ∀ a : Fin 2, (fiberFinset φ (c a)).image ϑ = {d 0, d 1} := by
    intro a; fin_cases a
    · simpa using isCyclicFiberPair_iff.mp hcyc 0
    · simpa [pair_comm] using isCyclicFiberPair_iff.mp hcyc 1
  have hX_ne : ∀ p : Fin 2 × Fin 2, (X p).Nonempty := by
    rintro ⟨a, b⟩
    have hmem : d b ∈ (fiberFinset φ (c a)).image ϑ := by
      rw [himg_eq a]; fin_cases b <;> simp
    obtain ⟨v, hv₁, hv₂⟩ := mem_image.mp hmem
    exact ⟨v, mem_inter.mpr ⟨hv₁, mem_fiberFinset_iff.mpr hv₂⟩⟩
  have hX_part : ∀ a : Fin 2, #(X (a, 0)) + #(X (a, 1)) = #(fiberFinset φ (c a)) := fun a ↦ by
    have hdisj : Disjoint (X (a, 0)) (X (a, 1)) := by
      rw [Finset.disjoint_left]; intro v hv₀ hv₁
      have hEq := (mem_fiberFinset_iff.mp (mem_inter.mp hv₀).2).symm.trans
        (mem_fiberFinset_iff.mp (mem_inter.mp hv₁).2)
      exact absurd (d.injective hEq) (by decide : (0 : Fin 2) ≠ 1)
    have hunion : X (a, 0) ∪ X (a, 1) = fiberFinset φ (c a) := by
      ext v; simp only [X, mem_union, mem_inter, mem_fiberFinset_iff]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hφv ↦ ?_⟩
      have hmem : ϑ v ∈ ({d 0, d 1} : Finset (Fin k)) :=
        himg_eq a ▸ mem_image_of_mem ϑ (mem_fiberFinset_iff.mpr hφv)
      rcases mem_insert.mp hmem with h₀ | h₁
      · exact Or.inl ⟨hφv, h₀⟩
      · exact Or.inr ⟨hφv, mem_singleton.mp h₁⟩
    rw [← card_union_of_disjoint hdisj, hunion]
  obtain ⟨⟨a₀, b₀⟩, _, hmin⟩ := exists_min_image (univ : Finset (Fin 2 × Fin 2))
    (fun p ↦ #(X p)) ⟨(0, 0), mem_univ _⟩
  have h4X : 4 * #(X (a₀, b₀)) ≤ #(fiberFinset φ (c 0)) + #(fiberFinset φ (c 1)) := by
    have h00 := hmin (0, 0) (mem_univ _)
    have h01 := hmin (0, 1) (mem_univ _)
    have h10 := hmin (1, 0) (mem_univ _)
    have h11 := hmin (1, 1) (mem_univ _)
    have hp0 := hX_part 0; have hp1 := hX_part 1
    omega
  let a₁ : Fin 2 := 1 - a₀
  let b₁ : Fin 2 := 1 - b₀
  have ha_ne : a₁ ≠ a₀ := by fin_cases a₀ <;> decide
  have hb_ne : b₁ ≠ b₀ := by fin_cases b₀ <;> decide
  have hc_pair : ({c a₀, c a₁} : Finset (Fin k)) = {c 0, c 1} := by
    fin_cases a₀ <;> simp [a₁, pair_comm]
  have hd_pair : ({d b₀, d b₁} : Finset (Fin k)) = {d 0, d 1} := by
    fin_cases b₀ <;> simp [b₁, pair_comm]
  obtain ⟨v, hvX⟩ := hX_ne (a₀, b₀)
  have hv_φ : v ∈ fiberFinset φ (c a₀) := (mem_inter.mp hvX).1
  have hv_ϑ : ϑ v = d b₀ := mem_fiberFinset_iff.mp (mem_inter.mp hvX).2
  obtain ⟨e, he, hv_e, hca₁_e, hJ_e, _, hord⟩ := prelim_B_pair_ordered hr hrk hkV hno hdeg hφ
    hv_φ (mem_erase.mpr ⟨c.injective.ne ha_ne, mem_univ _⟩)
  obtain ⟨u, hu_e, hu_φ⟩ := mem_image.mp hca₁_e
  have huv_ne : u ≠ v := fun hEq ↦
    c.injective.ne ha_ne (hu_φ.symm.trans (hEq ▸ mem_fiberFinset_iff.mp hv_φ))
  have hu_er : u ∈ e.erase v := mem_erase.mpr ⟨huv_ne, hu_e⟩
  have hu_ϑ : ϑ u = d b₁ := by
    have hmem : ϑ u ∈ ({d b₀, d b₁} : Finset (Fin k)) :=
      hd_pair.symm ▸ himg_eq a₁ ▸ mem_image_of_mem ϑ (mem_fiberFinset_iff.mpr hu_φ)
    rcases mem_insert.mp hmem with h₀ | h₁
    · exact absurd (hϑ.injOn he hu_e hv_e (h₀.trans hv_ϑ.symm)) huv_ne
    · exact mem_singleton.mp h₁
  have he'_sh : e.erase v ∈ H.shadow := UniformHypergraph.erase_mem_shadow he hv_e
  have hnbhd_sub : H.neighborhood (e.erase v) ⊆
      X (a₀, b₀) ∪ univ.filter (fun w ↦ φ w ∈ (e.image φ)ᶜ) := by
    intro w hw
    by_cases hw_ca₀ : φ w = c a₀
    · refine mem_union_left _ (mem_inter.mpr ⟨mem_fiberFinset_iff.mpr hw_ca₀,
        mem_fiberFinset_iff.mpr ?_⟩)
      have hw_mem : ϑ w ∈ ({d b₀, d b₁} : Finset (Fin k)) :=
        hd_pair.symm ▸ himg_eq a₀ ▸ mem_image_of_mem ϑ (mem_fiberFinset_iff.mpr hw_ca₀)
      rcases mem_insert.mp hw_mem with h₀ | h₁
      · exact h₀
      · have hw_ins : insert w (e.erase v) ∈ H.edges :=
          (mem_neighborhood_iff_insert_edges (by omega)
            (by rw [card_erase_of_mem hv_e, H.edge_card e he])).mp hw
        have hwu_ne : w ≠ u := fun hEq ↦ c.injective.ne ha_ne.symm (hw_ca₀ ▸ hEq ▸ hu_φ)
        exact absurd (hϑ.injOn hw_ins (mem_insert_self w _) (mem_insert_of_mem hu_er)
          ((mem_singleton.mp h₁).trans hu_ϑ.symm)) hwu_ne
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ w, mem_compl.mpr fun hw_img ↦ ?_⟩)
      obtain ⟨y, hy_e, hy_eq⟩ := mem_image.mp hw_img
      by_cases hyv : y = v
      · exact hw_ca₀ (hy_eq.symm.trans (hyv ▸ mem_fiberFinset_iff.mp hv_φ))
      · have hw_not_er : w ∉ e.erase v := fun hm ↦ H.notMem_neighborhood_self hm hw
        have hw_ins : insert w (e.erase v) ∈ H.edges :=
          (mem_neighborhood_iff_insert_edges (by omega)
            (by rw [card_erase_of_mem hv_e, H.edge_card e he])).mp hw
        exact hw_not_er ((hφ.injOn hw_ins (mem_insert_self w _)
          (mem_insert_of_mem (mem_erase.mpr ⟨hyv, hy_e⟩)) hy_eq.symm) ▸
            mem_erase.mpr ⟨hyv, hy_e⟩)
  have hcodeg_le : H.minPosCodegree ≤ #(X (a₀, b₀)) + ∑ j ∈ (e.image φ)ᶜ, #(fiberFinset φ j) :=
    (minPosCodegree_le_card_neighborhood (by omega) he'_sh).trans
      ((card_le_card hnbhd_sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_filter_mem_eq_sum_card_fiberFinset φ _).le _)))
  have himg_card : #(e.image φ) = r := mem_edges_complete.mp (hφ.image_mem he)
  have hc01_ne : c 0 ≠ c 1 := c.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  have hP_card : #({c 0, c 1} : Finset (Fin k)) = 2 := card_pair hc01_ne
  have hsum_pair_compl : (#(fiberFinset φ (c 0)) + #(fiberFinset φ (c 1))) +
      ∑ j ∈ ({c 0, c 1} : Finset (Fin k))ᶜ, #(fiberFinset φ j) = Fintype.card V := by
    have hpair_sum : #(fiberFinset φ (c 0)) + #(fiberFinset φ (c 1)) =
        ∑ j ∈ ({c 0, c 1} : Finset (Fin k)), #(fiberFinset φ j) :=
      (sum_pair (f := fun j ↦ #(fiberFinset φ j)) hc01_ne).symm
    rw [hpair_sum, sum_add_sum_compl, htot]
  by_cases hkr : k = r
  · have hcompl_empty : (e.image φ)ᶜ = ∅ := by
      rw [← card_eq_zero, card_compl, Fintype.card_fin, himg_card, hkr, Nat.sub_self]
    rw [hcompl_empty, sum_empty, add_zero] at hcodeg_le
    have h4deg : 4 * H.minPosCodegree ≤ #(fiberFinset φ (c 0)) + #(fiberFinset φ (c 1)) :=
      (Nat.mul_le_mul_left 4 hcodeg_le).trans h4X
    by_cases hr2 : r = 2
    · have hk2 : k = 2 := hkr.trans hr2
      have hpair_univ : ({c 0, c 1} : Finset (Fin k)) = univ :=
        eq_univ_of_card _ (by rw [hP_card, Fintype.card_fin, hk2])
      have hcompl0 : ({c 0, c 1} : Finset (Fin k))ᶜ = ∅ := by rw [hpair_univ, compl_univ]
      rw [hcompl0, sum_empty, add_zero] at hsum_pair_compl
      have hdeg_r := right_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg
      have hk2' : (k : ℝ) = 2 := by exact_mod_cast hk2
      have hr2' : (r : ℝ) = 2 := by exact_mod_cast hr2
      rw [hk2', hr2'] at hdeg_r
      have h4_real : 4 * (H.minPosCodegree : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast h4deg.trans_eq hsum_pair_compl
      norm_num at hdeg_r; linarith
    · have hr3 : 3 ≤ r := by omega
      have hgood_card : r ≤ #(goodColors k φ) :=
        prelim_D_card_goodColors_ge hr hrk hkV hno hdeg hφ
      have hgood_univ : goodColors k φ = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _)
        (by rw [Fintype.card_fin]; omega))
      have hrest_card : #(({c 0, c 1} : Finset (Fin k))ᶜ) = r - 2 := by
        rw [card_compl, Fintype.card_fin, hP_card, hkr]
      have hkr' : (k : ℝ) = (r : ℝ) := by exact_mod_cast hkr
      have hrest_ge : ((r - 2 : ℕ) : ℝ) * ((Fintype.card V : ℝ) / ((r : ℝ) + 2)) ≤
          ∑ j ∈ ({c 0, c 1} : Finset (Fin k))ᶜ, (#(fiberFinset φ j) : ℝ) := by
        calc ((r - 2 : ℕ) : ℝ) * ((Fintype.card V : ℝ) / ((r : ℝ) + 2))
            = ∑ _j ∈ ({c 0, c 1} : Finset (Fin k))ᶜ,
                ((Fintype.card V : ℝ) / ((k : ℝ) + 2)) := by
              rw [sum_const, nsmul_eq_mul, hrest_card, hkr']
          _ ≤ ∑ j ∈ ({c 0, c 1} : Finset (Fin k))ᶜ, (#(fiberFinset φ j) : ℝ) :=
              sum_le_sum fun j _ ↦ isGoodSet_iff.mp (mem_goodColors_iff.mp
                (hgood_univ.symm ▸ mem_univ j))
      have hdeg_l := left_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg
      rw [hkr'] at hdeg_l
      have hsum_real : ((#(fiberFinset φ (c 0)) : ℝ) + (#(fiberFinset φ (c 1)) : ℝ)) +
          ∑ j ∈ ({c 0, c 1} : Finset (Fin k))ᶜ, (#(fiberFinset φ j) : ℝ) =
            (Fintype.card V : ℝ) := by exact_mod_cast hsum_pair_compl
      have h4_real : 4 * (H.minPosCodegree : ℝ) ≤
          (#(fiberFinset φ (c 0)) : ℝ) + (#(fiberFinset φ (c 1)) : ℝ) := by exact_mod_cast h4deg
      rw [Nat.cast_sub (by omega : 2 ≤ r)] at hrest_ge
      have hden_pos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos] at hdeg_l
      rw [mul_div_assoc', div_le_iff₀ hden_pos] at hrest_ge
      have := mul_le_mul_of_nonneg_right h4_real hden_pos.le
      have := congrArg (· * ((r : ℝ) + 2)) hsum_real
      norm_num at *; nlinarith
  · have hr1k : r + 1 ≤ k := by omega
    let P : Finset (Fin k) := {c 0, c 1}
    have hP_eq' : ({c a₀, c a₁} : Finset (Fin k)) = P := hc_pair
    have hP_sub_e : P ⊆ e.image φ := by
      rw [← hP_eq']
      intro x hx; rcases mem_insert.mp hx with rfl | hx₁
      · exact (mem_fiberFinset_iff.mp hv_φ) ▸ mem_image_of_mem φ hv_e
      · exact mem_singleton.mp hx₁ ▸ hca₁_e
    have hcompl_card : #((e.image φ)ᶜ) = k - r := by
      rw [card_compl, Fintype.card_fin, himg_card]
    by_cases hregime : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ)
    · let J' : Finset (Fin k) := largeColors k φ \ P
      let s : ℕ := #J'
      have hs_le : s ≤ r - 2 :=
        (card_le_card sdiff_subset).trans (prelim_A_card_largeColors_le hr hrk hkV hno hdeg hφ)
      let M : Finset (Fin k) := (largeColors k φ ∪ P)ᶜ
      have hJP_eq : largeColors k φ ∪ P = J' ∪ P := sdiff_union_self_eq_union.symm
      have hdisj_J'P : Disjoint J' P := disjoint_sdiff_self_left
      have hM_card : #M = k - s - 2 := by
        rw [card_compl, Fintype.card_fin, hJP_eq, card_union_of_disjoint hdisj_J'P, hP_card]
        omega
      have hM_pos : 1 ≤ k - s - 2 := by omega
      have hcompl_sub_M : (e.image φ)ᶜ ⊆ M :=
        compl_subset_compl.mpr (union_subset hJ_e hP_sub_e)
      have havg_nat : #M * ∑ j ∈ (e.image φ)ᶜ, #(fiberFinset φ j) ≤
          #((e.image φ)ᶜ) * ∑ j ∈ M, #(fiberFinset φ j) := by
        refine card_mul_sum_le_of_le_sdiff Subset.rfl (card_le_card hcompl_sub_M)
          fun b hb a ha ↦ hord a ?_ b hb
        obtain ⟨haM, ha_not_compl⟩ := mem_sdiff.mp ha
        have ha_img : a ∈ e.image φ := Finset.notMem_compl.mp ha_not_compl
        have ha_not_P : a ∉ P := fun haP ↦ (mem_compl.mp haM) (mem_union_right _ haP)
        exact mem_sdiff.mpr ⟨ha_img, hP_eq'.symm ▸ ha_not_P⟩
      rw [hM_card, hcompl_card] at havg_nat
      have hden_M : (0 : ℝ) < ((k - s - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hM_pos
      have havg_real : (∑ j ∈ (e.image φ)ᶜ, (#(fiberFinset φ j) : ℝ)) ≤
          (((k - r : ℕ) : ℝ) / ((k - s - 2 : ℕ) : ℝ)) *
            ∑ j ∈ M, (#(fiberFinset φ j) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_M]
        have h1 : ((k - s - 2 : ℕ) : ℝ) * ∑ j ∈ (e.image φ)ᶜ, (#(fiberFinset φ j) : ℝ) ≤
            ((k - r : ℕ) : ℝ) * ∑ j ∈ M, (#(fiberFinset φ j) : ℝ) := by exact_mod_cast havg_nat
        linarith
      have hdeg_r := right_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg
      have hcodeg_real : 4 * (H.minPosCodegree : ℝ) ≤
          ((#(fiberFinset φ (c 0)) : ℝ) + (#(fiberFinset φ (c 1)) : ℝ)) +
            4 * (((k - r : ℕ) : ℝ) / ((k - s - 2 : ℕ) : ℝ)) *
              ∑ j ∈ M, (#(fiberFinset φ j) : ℝ) := by
        have hc1 : (H.minPosCodegree : ℝ) ≤ (#(X (a₀, b₀)) : ℝ) +
            ∑ j ∈ (e.image φ)ᶜ, (#(fiberFinset φ j) : ℝ) := by exact_mod_cast hcodeg_le
        have hc2 : 4 * (#(X (a₀, b₀)) : ℝ) ≤
            (#(fiberFinset φ (c 0)) : ℝ) + (#(fiberFinset φ (c 1)) : ℝ) := by exact_mod_cast h4X
        linarith
      have hM_small : ∑ j ∈ M, (#(fiberFinset φ j) : ℝ) ≤
          ((k - s - 2 : ℕ) : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
        calc ∑ j ∈ M, (#(fiberFinset φ j) : ℝ)
            ≤ ∑ _j ∈ M, (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := sum_le_sum fun j hj ↦ by
              have hj_not : j ∉ largeColors k φ := fun hjJ ↦
                (mem_compl.mp hj) (mem_union_left _ hjJ)
              rw [mem_largeColors_iff, isLargeSet_iff] at hj_not
              exact (not_le.mp hj_not).le
          _ = ((k - s - 2 : ℕ) : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
              rw [sum_const, nsmul_eq_mul, hM_card]
      have hJ'_large : (s : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) ≤
          ∑ j ∈ J', (#(fiberFinset φ j) : ℝ) := by
        calc (s : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2))
            = ∑ _j ∈ J', (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ J', (#(fiberFinset φ j) : ℝ) := sum_le_sum fun j hj ↦
              isLargeSet_iff.mp (mem_largeColors_iff.mp (mem_sdiff.mp hj).1)
      have hpart_all : (#(fiberFinset φ (c 0)) : ℝ) + (#(fiberFinset φ (c 1)) : ℝ) +
          ∑ j ∈ M, (#(fiberFinset φ j) : ℝ) + ∑ j ∈ J', (#(fiberFinset φ j) : ℝ) =
            (Fintype.card V : ℝ) := by
        have hPc_eq : Pᶜ = M ∪ J' := by
          ext x; simp only [M, J', mem_compl, mem_union, mem_sdiff]
          tauto
        have hdisj_MJ' : Disjoint M J' := by
          rw [Finset.disjoint_left]; intro x hxM hxJ'
          exact (mem_compl.mp hxM) (mem_union_left _ (mem_sdiff.mp hxJ').1)
        have hnat_eq : (#(fiberFinset φ (c 0)) + #(fiberFinset φ (c 1))) +
            (∑ j ∈ M, #(fiberFinset φ j) + ∑ j ∈ J', #(fiberFinset φ j)) = Fintype.card V := by
          rw [← sum_union hdisj_MJ', ← hPc_eq]; exact hsum_pair_compl
        have hcast : (((#(fiberFinset φ (c 0)) + #(fiberFinset φ (c 1))) +
            (∑ j ∈ M, #(fiberFinset φ j) + ∑ j ∈ J', #(fiberFinset φ j)) : ℕ) : ℝ) =
              (Fintype.card V : ℝ) := by exact_mod_cast hnat_eq
        push_cast at hcast; linarith
      have hcoef_nonneg : 0 ≤ 4 * (((k - r : ℕ) : ℝ) / ((k - s - 2 : ℕ) : ℝ)) - 1 := by
        rw [le_sub_iff_add_le, zero_add, mul_div_assoc', one_le_div hden_M,
          Nat.cast_sub hrk, Nat.cast_sub (by omega : 2 ≤ k - s), Nat.cast_sub (by omega : s ≤ k)]
        norm_num; linarith
      have hmul_small := mul_le_mul_of_nonneg_left hM_small hcoef_nonneg
      have hcancel : (4 * (((k - r : ℕ) : ℝ) / ((k - s - 2 : ℕ) : ℝ)) - 1) *
          (((k - s - 2 : ℕ) : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2))) =
          (4 * ((k : ℝ) - r) - ((k : ℝ) - s - 2)) *
            (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
        have hne_M : ((k - s - 2 : ℕ) : ℝ) ≠ 0 := hden_M.ne'
        have hc1 : ((k - r : ℕ) : ℝ) = (k : ℝ) - r := Nat.cast_sub hrk
        have hc2 : ((k - s - 2 : ℕ) : ℝ) = (k : ℝ) - s - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ k - s), Nat.cast_sub (by omega : s ≤ k)]; push_cast; rfl
        field_simp [hne_M]; rw [hc1, hc2]
      rw [hcancel] at hmul_small
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hden_3k : (3 * (k : ℝ) - 2) ≠ 0 := by linarith
      have hcomb : 4 * ((3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ)) -
          (4 * ((k : ℝ) - r) - ((k : ℝ) - s - 2)) *
            (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) +
          (s : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) =
            (Fintype.card V : ℝ) := by field_simp [hden_3k]; ring
      linarith
    · push Not at hregime
      have h3k_le : 3 * k ≤ 4 * r - 3 := by
        have : 3 * (k : ℝ) < 4 * (r : ℝ) - 2 := by linarith
        have hnat : 3 * k + 2 < 4 * r := by exact_mod_cast (by linarith :
          (3 * k + 2 : ℝ) < 4 * (r : ℝ))
        omega
      let A : Finset (Fin k) := e.image φ \ P
      have hA_card : #A = r - 2 := by
        rw [card_sdiff_of_subset hP_sub_e, himg_card, hP_card]
      have hPc_part : Pᶜ = (e.image φ)ᶜ ∪ A := by
        ext x; simp only [A, mem_compl, mem_union, mem_sdiff]
        exact ⟨fun hxP ↦ if hx : x ∈ e.image φ then Or.inr ⟨hx, hxP⟩ else Or.inl hx,
          fun h ↦ h.elim (fun hx hP ↦ hx (hP_sub_e hP)) And.right⟩
      have hdisj_compl_A : Disjoint (e.image φ)ᶜ A := by
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        exact (mem_compl.mp hx₁) (mem_sdiff.mp hx₂).1
      have hA_ord : ∀ a ∈ A, ∀ b ∈ (e.image φ)ᶜ, #(fiberFinset φ b) ≤ #(fiberFinset φ a) :=
        fun a ha b hb ↦ hord a (hP_eq' ▸ ha) b hb
      have hgood_card : r ≤ #(goodColors k φ) :=
        prelim_D_card_goodColors_ge hr hrk hkV hno hdeg hφ
      have hgood_Pc : r - 2 ≤ #(goodColors k φ \ P) := by
        have := card_sdiff_add_card_inter (goodColors k φ) P
        have : #(goodColors k φ ∩ P) ≤ 2 := (card_le_card inter_subset_right).trans_eq hP_card
        omega
      have hA_good : A ⊆ goodColors k φ := by
        intro a₀ ha₀
        by_contra ha₀_bad
        have hcompl_bad : ∀ b ∈ (e.image φ)ᶜ, b ∉ goodColors k φ := fun b hb hb_good ↦
          ha₀_bad (mem_goodColors_iff_nat.mpr ((mem_goodColors_iff_nat.mp hb_good).trans
            (Nat.mul_le_mul_left (k + 2) (hA_ord a₀ ha₀ b hb))))
        have hsub_er : goodColors k φ \ P ⊆ A.erase a₀ := fun x hx ↦ by
          obtain ⟨hx_good, hx_not_P⟩ := mem_sdiff.mp hx
          have hx_Pc : x ∈ Pᶜ := mem_compl.mpr hx_not_P
          rw [hPc_part] at hx_Pc
          rcases mem_union.mp hx_Pc with hx_c | hx_A
          · exact absurd hx_good (hcompl_bad x hx_c)
          · exact mem_erase.mpr ⟨fun hEq ↦ ha₀_bad (hEq ▸ hx_good), hx_A⟩
        have hle_er := card_le_card hsub_er
        rw [card_erase_of_mem ha₀, hA_card] at hle_er
        omega
      obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := exists_subset_card_eq (s := A) (n := 3 * (k - r))
        (by rw [hA_card]; omega)
      have h3compl_le : 3 * ∑ b ∈ (e.image φ)ᶜ, #(fiberFinset φ b) ≤
          ∑ a ∈ A₁, #(fiberFinset φ a) := by
        obtain ⟨b₀, hb₀, hb₀_max⟩ := exists_max_image (e.image φ)ᶜ (fun b ↦ #(fiberFinset φ b))
          (card_pos.mp (by rw [hcompl_card]; omega))
        calc 3 * ∑ b ∈ (e.image φ)ᶜ, #(fiberFinset φ b)
            ≤ 3 * ∑ _b ∈ (e.image φ)ᶜ, #(fiberFinset φ b₀) :=
              Nat.mul_le_mul_left 3 (sum_le_sum fun b hb ↦ hb₀_max b hb)
          _ = ∑ _a ∈ A₁, #(fiberFinset φ b₀) := by
              rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, hcompl_card, hA₁_card, mul_assoc]
          _ ≤ ∑ a ∈ A₁, #(fiberFinset φ a) :=
              sum_le_sum fun a ha ↦ hA_ord a (hA₁_sub ha) b₀ hb₀
      have hrem_card : #(A \ A₁) = 4 * r - 3 * k - 2 := by
        rw [card_sdiff_of_subset hA₁_sub, hA_card, hA₁_card]; omega
      have hrem_good : ((4 * r - 3 * k - 2 : ℕ) : ℝ) *
          ((Fintype.card V : ℝ) / ((k : ℝ) + 2)) ≤
            ∑ a ∈ A \ A₁, (#(fiberFinset φ a) : ℝ) := by
        calc ((4 * r - 3 * k - 2 : ℕ) : ℝ) * ((Fintype.card V : ℝ) / ((k : ℝ) + 2))
            = ∑ _a ∈ A \ A₁, ((Fintype.card V : ℝ) / ((k : ℝ) + 2)) := by
              rw [sum_const, nsmul_eq_mul, hrem_card]
          _ ≤ ∑ a ∈ A \ A₁, (#(fiberFinset φ a) : ℝ) :=
              sum_le_sum fun a ha ↦
                isGoodSet_iff.mp (mem_goodColors_iff.mp (hA_good (mem_sdiff.mp ha).1))
      have hPc_sum : ∑ j ∈ Pᶜ, #(fiberFinset φ j) =
          ∑ b ∈ (e.image φ)ᶜ, #(fiberFinset φ b) +
            (∑ a ∈ A₁, #(fiberFinset φ a) + ∑ a ∈ A \ A₁, #(fiberFinset φ a)) := by
        rw [hPc_part, sum_union hdisj_compl_A, ← sum_sdiff hA₁_sub, add_comm (∑ a ∈ A \ A₁, _)]
      have hdeg_l := left_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg
      have h4_codeg : 4 * (H.minPosCodegree : ℝ) ≤
          ((#(fiberFinset φ (c 0)) : ℝ) + (#(fiberFinset φ (c 1)) : ℝ)) +
            4 * ∑ b ∈ (e.image φ)ᶜ, (#(fiberFinset φ b) : ℝ) := by
        have hc1 : (H.minPosCodegree : ℝ) ≤ (#(X (a₀, b₀)) : ℝ) +
            ∑ j ∈ (e.image φ)ᶜ, (#(fiberFinset φ j) : ℝ) := by exact_mod_cast hcodeg_le
        have hc2 : 4 * (#(X (a₀, b₀)) : ℝ) ≤
            (#(fiberFinset φ (c 0)) : ℝ) + (#(fiberFinset φ (c 1)) : ℝ) := by exact_mod_cast h4X
        linarith
      have h3_real : 3 * ∑ b ∈ (e.image φ)ᶜ, (#(fiberFinset φ b) : ℝ) ≤
          ∑ a ∈ A₁, (#(fiberFinset φ a) : ℝ) := by exact_mod_cast h3compl_le
      have htot_real : ((#(fiberFinset φ (c 0)) : ℝ) + (#(fiberFinset φ (c 1)) : ℝ)) +
          (∑ b ∈ (e.image φ)ᶜ, (#(fiberFinset φ b) : ℝ) +
            (∑ a ∈ A₁, (#(fiberFinset φ a) : ℝ) + ∑ a ∈ A \ A₁, (#(fiberFinset φ a) : ℝ))) =
          (Fintype.card V : ℝ) := by
        have h1 := hsum_pair_compl
        change (#(fiberFinset φ (c 0)) + #(fiberFinset φ (c 1))) + ∑ j ∈ Pᶜ, #(fiberFinset φ j) =
          Fintype.card V at h1
        rw [hPc_sum] at h1; exact_mod_cast h1
      have hcast_rem : ((4 * r - 3 * k - 2 : ℕ) : ℝ) = 4 * (r : ℝ) - 3 * k - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 4 * r - 3 * k), Nat.cast_sub (by omega : 3 * k ≤ 4 * r)]
        push_cast; ring
      rw [hcast_rem] at hrem_good
      have hcomb : 4 * (((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ)) +
          (4 * (r : ℝ) - 3 * k - 2) * ((Fintype.card V : ℝ) / ((k : ℝ) + 2)) =
            (Fintype.card V : ℝ) := by
        have hden : ((k : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hden]; ring
      linarith

/-- Every color subset $T \subseteq \mathrm{Fin}\,k$ carrying a cyclic fiber structure under the
standing assumptions satisfies $|T| \ge 3$. -/
theorem cyclic_structure_card_ge_three {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {T : Finset (Fin k)} (hT : HasCyclicFiberStructure φ ϑ T) :
    3 ≤ #T := by
  obtain ⟨t, ht, c, d, rfl, hcyc⟩ := hasCyclicFiberStructure_iff.mp hT
  rw [card_map, card_univ, Fintype.card_fin]
  exact hcyc.three_le hr hrk hkV hno hdeg hφ hϑ

end CyclicStructure

end Papers.arxiv_2409_01654
