module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee M Gunderson, Gecia Bravo-Hermsdorff,
   Peter Orbanz, "The Graph Pencil Method: Mapping Subgraph Densities to Stochastic Block
   Models", arXiv:2402.00188 (v1), https://arxiv.org/abs/2402.00188v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2402_00188.Defs
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Unbiased

/-!
# Recursive Counting of Injective Tootsie-Roll Homomorphisms

Formalizes Section 5 (`070themethodDataToSBM.tex:13-55`, Eqs (28)–(34)) of `arXiv:2402.00188v1`:
matrix counting of injective homomorphisms `tootsieRollGraph hasEdge ℓ c r →g G` via
`A² = D + Λ`, Hadamard products, unbiased `SBM(π, B)` density estimation, and the Eq. (31)
counterexample on `K₅`.

## Main declarations

- `twoHopCountMatrix`, `leftDegCountMatrix`, `rightDegCountMatrix`: `Λ = A² - D`, `L`, `R = Lᵀ`.
- `tootsieCountMatrix`, `tootsieCountMatrix_apply_eq_card_injHom`: repaired `M^{(ℓ,c,r)}` recursion.
- `tootsieCountSum`, `tootsieInjDensity`,
  `integral_tootsieInjDensity_sampleGraph_eq_sbmHomDensity`: Eqs (33)–(34) and unbiasedness.
- `literalRightStep`, `literalRightStep_ne_injHomCount_K5`, `tootsieCountMatrix_K5_1_0_1`:
  counterexample on `K₅` (`9 ≠ 6`) for literal Eq. (31) (`070themethodDataToSBM.tex:37`).

## Source correspondence

- `070themethodDataToSBM.tex:15-43` (inline `A² = D + Λ` and Eqs (28)–(32)): recursive counting
  matrices and exact injective homomorphism bijection (repairing `r - 1` to `r` in Eq. (31)).
- `070themethodDataToSBM.tex:49-54` (Eqs (33)–(34)): total counts, injective density estimator,
  and unbiasedness under `TauCeti.DenseGraphLimits.sampleGraph`.

## Formalization notes

- `070themethodDataToSBM.tex:37` (Eq. (31)): repaired `r - 1` to `r` in
  `tootsieCountMatrix`, and proved the literal Eq. (31) discrepancy on `K₅` at `(1, 0, 1)`
  (`9 ≠ 6`) in `literalRightStep_ne_injHomCount_K5`.
-/

public section

namespace Papers.arxiv_2402_00188

open Finset Matrix SimpleGraph TauCeti.DenseGraphLimits

/-! ### Two-hop and deleted-root degree matrices -/

section CountMatrices

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The traceless two-hop adjacency matrix `Λ = A² - D` (`070themethodDataToSBM.tex:15`). -/
def twoHopCountMatrix : Matrix V V ℤ :=
  G.adjMatrix ℤ * G.adjMatrix ℤ - Matrix.diagonal (fun i ↦ (G.degree i : ℤ))

/-- Definitional unfolding of `twoHopCountMatrix`. -/
theorem twoHopCountMatrix_def : twoHopCountMatrix G =
    G.adjMatrix ℤ * G.adjMatrix ℤ - Matrix.diagonal (fun i ↦ (G.degree i : ℤ)) := (rfl)

/-- Two-hop adjacency decomposition (`070themethodDataToSBM.tex:15`): `A² = D + Λ`. -/
theorem adjMatrix_sq_eq_diagonal_add_twoHopCountMatrix :
    G.adjMatrix ℤ * G.adjMatrix ℤ =
      Matrix.diagonal (fun i ↦ (G.degree i : ℤ)) + twoHopCountMatrix G := by
  rw [twoHopCountMatrix_def, add_sub_cancel]

private lemma adjMatrix_mul_adjMatrix_apply (i j : V) :
    (G.adjMatrix ℤ * G.adjMatrix ℤ) i j = (#(G.neighborFinset i ∩ G.neighborFinset j) : ℤ) := by
  rw [SimpleGraph.adjMatrix_mul_apply]
  have hfilt : (G.neighborFinset i).filter (fun u ↦ G.Adj u j) =
      G.neighborFinset i ∩ G.neighborFinset j := by
    ext u; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
  rw [← hfilt, Finset.card_filter]; simp [SimpleGraph.adjMatrix_apply]

/-- The diagonal entries of `twoHopCountMatrix G` vanish. -/
@[simp]
theorem twoHopCountMatrix_diag (i : V) : twoHopCountMatrix G i i = 0 := by
  rw [twoHopCountMatrix_def, Matrix.sub_apply, Matrix.diagonal_apply_eq,
    SimpleGraph.adjMatrix_mul_self_apply_self, sub_self]

/-- Off-diagonal entries of `twoHopCountMatrix G` count common neighbors `#(N(i) ∩ N(j))`. -/
theorem twoHopCountMatrix_offDiag {i j : V} (hij : i ≠ j) :
    twoHopCountMatrix G i j = (#(G.neighborFinset i ∩ G.neighborFinset j) : ℤ) := by
  rw [twoHopCountMatrix_def, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, sub_zero,
    adjMatrix_mul_adjMatrix_apply]

/-- The matrix `L = D * (1 - I) - A` of left-deleted degrees (`070themethodDataToSBM.tex:31`). -/
def leftDegCountMatrix : Matrix V V ℤ :=
  Matrix.diagonal (fun i ↦ (G.degree i : ℤ)) * (Matrix.of (fun _ _ ↦ 1) - 1) - G.adjMatrix ℤ

/-- Definitional unfolding of `leftDegCountMatrix`. -/
theorem leftDegCountMatrix_def : leftDegCountMatrix G =
    Matrix.diagonal (fun i ↦ (G.degree i : ℤ)) * (Matrix.of (fun _ _ ↦ 1) - 1) -
      G.adjMatrix ℤ := (rfl)

/-- The matrix `R = Lᵀ` of right-deleted degrees (`070themethodDataToSBM.tex:33`). -/
def rightDegCountMatrix : Matrix V V ℤ := (leftDegCountMatrix G)ᵀ

/-- Definitional unfolding of `rightDegCountMatrix`. -/
theorem rightDegCountMatrix_def : rightDegCountMatrix G = (leftDegCountMatrix G)ᵀ := (rfl)

/-- Entrywise characterization of `rightDegCountMatrix` as `Lᵀ`. -/
@[simp]
theorem rightDegCountMatrix_apply (i j : V) :
    rightDegCountMatrix G i j = leftDegCountMatrix G j i := (rfl)

/-- The diagonal entries of `leftDegCountMatrix G` vanish. -/
@[simp]
theorem leftDegCountMatrix_diag (i : V) : leftDegCountMatrix G i i = 0 := by
  rw [leftDegCountMatrix_def, Matrix.sub_apply, Matrix.mul_apply]; simp [Matrix.diagonal_apply]

/-- Off-diagonal entries of `leftDegCountMatrix G` count neighbors of `i` other than `j`. -/
theorem leftDegCountMatrix_offDiag {i j : V} (hij : i ≠ j) :
    leftDegCountMatrix G i j = (#((G.neighborFinset i).erase j) : ℤ) := by
  rw [leftDegCountMatrix_def, Matrix.sub_apply, Matrix.mul_apply]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hij, sub_zero, mul_one,
    SimpleGraph.adjMatrix_apply, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hadj : G.Adj i j
  · have hj : j ∈ G.neighborFinset i := (SimpleGraph.mem_neighborFinset G i j).mpr hadj
    rw [Finset.card_erase_of_mem hj, Int.ofNat_sub (Finset.card_pos.mpr ⟨j, hj⟩),
      Int.ofNat_one]; simp [hadj]
  · rw [Finset.erase_eq_self.mpr (by simpa [SimpleGraph.mem_neighborFinset] using hadj)]
    simp [hadj]

/-- The diagonal entries of `rightDegCountMatrix G` vanish. -/
theorem rightDegCountMatrix_diag (i : V) : rightDegCountMatrix G i i = 0 := by
  rw [rightDegCountMatrix_apply, leftDegCountMatrix_diag]

/-- Off-diagonal entries of `rightDegCountMatrix G` count neighbors of `j` other than `i`. -/
theorem rightDegCountMatrix_offDiag {i j : V} (hij : i ≠ j) :
    rightDegCountMatrix G i j = (#((G.neighborFinset j).erase i) : ℤ) := by
  rw [rightDegCountMatrix_apply, leftDegCountMatrix_offDiag G hij.symm]

end CountMatrices

/-! ### Recursive matrix construction for birooted tootsie-roll counts -/

section TootsieRecursion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def tootsieRecZero : ℕ → Matrix V V ℤ
  | 0 => Matrix.of (fun _ _ ↦ 1) - 1
  | c + 1 => tootsieRecZero c ⊙ (twoHopCountMatrix G - (c : ℤ) • Matrix.of fun _ _ ↦ 1)

private def tootsieRecBase : ℕ → ℕ → Matrix V V ℤ
  | 0, c => tootsieRecZero G c
  | ℓ + 1, c =>
      tootsieRecBase ℓ c ⊙ (leftDegCountMatrix G - ((ℓ + c : ℕ) : ℤ) • Matrix.of fun _ _ ↦ 1)

private def tootsieRec : ℕ → ℕ → ℕ → Matrix V V ℤ
  | 0, ℓ, c => tootsieRecBase G ℓ c
  | r + 1, ℓ, c =>
      tootsieRec r ℓ c ⊙ (rightDegCountMatrix G - ((r + c : ℕ) : ℤ) • Matrix.of fun _ _ ↦ 1) -
        (ℓ : ℤ) • (if 0 < ℓ then tootsieRec r (ℓ - 1) (c + 1) else 0)

/-- The repaired recursive matrix `M^{(ℓ, c, r)}` (and central-edge variant `hasEdge = true`)
counting injective homomorphisms from `tootsieRollGraph hasEdge ℓ c r` into `G` rooted at `(i, j)`
(`070themethodDataToSBM.tex:24-43`). Repairs Eq (31) using `r` in `- ℓ • M^{(ℓ - 1, c + 1, r)}`. -/
def tootsieCountMatrix (hasEdge : Bool) (ℓ c r : ℕ) : Matrix V V ℤ :=
  if hasEdge then tootsieRec G r ℓ c ⊙ G.adjMatrix ℤ else tootsieRec G r ℓ c

/-- Base case `(0, 0, 0)` without central edge (`070themethodDataToSBM.tex:24`): `1 - I`. -/
theorem tootsieCountMatrix_false_zero_zero_zero :
    tootsieCountMatrix G false 0 0 0 = Matrix.of (fun _ _ ↦ 1) - 1 := (rfl)

/-- Common-neighbor step `(0, c + 1, 0)` (`070themethodDataToSBM.tex:25`). -/
theorem tootsieCountMatrix_false_zero_succ_zero (c : ℕ) :
    tootsieCountMatrix G false 0 (c + 1) 0 = tootsieCountMatrix G false 0 c 0 ⊙
      (twoHopCountMatrix G - (c : ℤ) • Matrix.of fun _ _ ↦ 1) := (rfl)

/-- Left-leaf step `(ℓ + 1, c, 0)` (`070themethodDataToSBM.tex:36`). -/
theorem tootsieCountMatrix_false_succ_zero (ℓ c : ℕ) :
    tootsieCountMatrix G false (ℓ + 1) c 0 = tootsieCountMatrix G false ℓ c 0 ⊙
      (leftDegCountMatrix G - ((ℓ + c : ℕ) : ℤ) • Matrix.of fun _ _ ↦ 1) := (rfl)

/-- Repaired right-leaf step `(ℓ, c, r + 1)` (`070themethodDataToSBM.tex:37`, using `r` in place of
the source's `r - 1`). -/
theorem tootsieCountMatrix_false_succ_right (ℓ c r : ℕ) :
    tootsieCountMatrix G false ℓ c (r + 1) =
      tootsieCountMatrix G false ℓ c r ⊙
          (rightDegCountMatrix G - ((r + c : ℕ) : ℤ) • Matrix.of fun _ _ ↦ 1) -
        (ℓ : ℤ) • (if 0 < ℓ then tootsieCountMatrix G false (ℓ - 1) (c + 1) r else 0) := (rfl)

/-- Right-leaf step when `ℓ = 0`. -/
theorem tootsieCountMatrix_false_zero_succ_right (c r : ℕ) :
    tootsieCountMatrix G false 0 c (r + 1) = tootsieCountMatrix G false 0 c r ⊙
      (rightDegCountMatrix G - ((r + c : ℕ) : ℤ) • Matrix.of fun _ _ ↦ 1) := by
  rw [tootsieCountMatrix_false_succ_right]; simp

/-- Right-leaf step when `ℓ` is a successor `ℓ + 1`. -/
theorem tootsieCountMatrix_false_succ_succ_right (ℓ c r : ℕ) :
    tootsieCountMatrix G false (ℓ + 1) c (r + 1) =
      tootsieCountMatrix G false (ℓ + 1) c r ⊙
          (rightDegCountMatrix G - ((r + c : ℕ) : ℤ) • Matrix.of fun _ _ ↦ 1) -
        ((ℓ + 1 : ℕ) : ℤ) • tootsieCountMatrix G false ℓ (c + 1) r := by
  rw [tootsieCountMatrix_false_succ_right]; simp

/-- Central-edge inclusion (`070themethodDataToSBM.tex:42`): Hadamard product with `A`. -/
theorem tootsieCountMatrix_true (ℓ c r : ℕ) :
    tootsieCountMatrix G true ℓ c r = tootsieCountMatrix G false ℓ c r ⊙ G.adjMatrix ℤ := (rfl)

/-- Every diagonal entry of `tootsieCountMatrix G hasEdge ℓ c r` vanishes. -/
@[simp]
theorem tootsieCountMatrix_diag (hasEdge : Bool) (ℓ c r : ℕ) (i : V) :
    tootsieCountMatrix G hasEdge ℓ c r i i = 0 := by
  cases hasEdge
  · induction r generalizing ℓ c with
    | zero => induction ℓ generalizing c with
      | zero => induction c with
        | zero => rw [tootsieCountMatrix_false_zero_zero_zero]; simp
        | succ c ih => rw [tootsieCountMatrix_false_zero_succ_zero, hadamard_apply, ih, zero_mul]
      | succ ℓ ih => rw [tootsieCountMatrix_false_succ_zero, hadamard_apply, ih, zero_mul]
    | succ r ih =>
      rw [tootsieCountMatrix_false_succ_right, Matrix.sub_apply, hadamard_apply, ih, zero_mul,
        zero_sub, Matrix.smul_apply]; split_ifs <;> simp [ih]
  · rw [tootsieCountMatrix_true, hadamard_apply, SimpleGraph.adjMatrix_apply]; simp

end TootsieRecursion

/-! ### Combinatorial bijection and proof of exact injective homomorphism counts -/

section FinHelpers

private lemma sigma_subtype_ext {α β : Type*} (s : α → Finset β) {a₁ a₂ : α} (ha : a₁ = a₂)
    {b₁ b₂ : β} {h₁ : b₁ ∈ s a₁} {h₂ : b₂ ∈ s a₂} (hb : b₁ = b₂) :
    (⟨a₁, ⟨b₁, h₁⟩⟩ : Σ a, {b // b ∈ s a}) = ⟨a₂, ⟨b₂, h₂⟩⟩ := by
  subst ha; subst hb; rfl

private lemma card_sigma_subtype_const {α β : Type*} [Finite α]
    {s : α → Finset β} {c : ℤ} (hc : ∀ a, (#(s a) : ℤ) = c) :
    (Nat.card (Σ a : α, {b : β // b ∈ s a}) : ℤ) = (Nat.card α : ℤ) * c := by
  classical
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  simp_rw [Fintype.card_coe, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma snoc_last' {V : Type*} {n : ℕ} (f : Fin n → V) (x : V) :
    (Fin.snoc f x : Fin (n + 1) → V) (Fin.last n) = x := Fin.snoc_last (α := fun _ ↦ V) x f

private lemma init_snoc' {V : Type*} {n : ℕ} (f : Fin n → V) (x : V) :
    Fin.init (Fin.snoc f x : Fin (n + 1) → V) = f := Fin.init_snoc (α := fun _ ↦ V) x f

private lemma snoc_mem {V : Type*} {n : ℕ} {f : Fin n → V} {x : V} {s : Finset V}
    (hf : ∀ a, f a ∈ s) (hx : x ∈ s) : ∀ a, (Fin.snoc f x : Fin (n + 1) → V) a ∈ s :=
  Fin.lastCases (by simpa [Fin.snoc_last] using hx) fun a ↦ by simpa [Fin.snoc_castSucc] using hf a

private lemma snoc_inj {V : Type*} [DecidableEq V] {n : ℕ} {f : Fin n → V} {x : V}
    (hf : Function.Injective f) (hx : x ∉ Finset.univ.image f) :
    Function.Injective (Fin.snoc f x : Fin (n + 1) → V) := fun a b hab ↦ by
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
  · rfl
  · exact absurd (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab.symm⟩) hx
  · exact absurd (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab⟩) hx
  · exact congrArg Fin.castSucc (hf hab)

private lemma snoc_ne {V : Type*} {n m : ℕ} {f : Fin n → V} {x : V} {g : Fin m → V}
    (hfg : ∀ a b, f a ≠ g b) (hx : ∀ b, x ≠ g b) :
    ∀ a b, (Fin.snoc f x : Fin (n + 1) → V) a ≠ g b :=
  Fin.lastCases (fun b ↦ by simpa [Fin.snoc_last] using hx b) fun a b ↦ by
    simpa [Fin.snoc_castSucc] using hfg a b

private lemma ne_snoc {V : Type*} {n m : ℕ} {f : Fin n → V} {g : Fin m → V} {x : V}
    (hfg : ∀ a b, f a ≠ g b) (hx : ∀ a, f a ≠ x) :
    ∀ a b, f a ≠ (Fin.snoc g x : Fin (m + 1) → V) b :=
  fun a b h ↦ snoc_ne (fun b a ↦ (hfg a b).symm) (fun a ↦ (hx a).symm) b a h.symm

private lemma insertNth_mem {V : Type*} {n : ℕ} (k : Fin (n + 1)) {x : V} {f : Fin n → V}
    {s : Finset V} (hx : x ∈ s) (hf : ∀ a, f a ∈ s) (a : Fin (n + 1)) :
    (Fin.insertNth k x f : Fin (n + 1) → V) a ∈ s := by
  by_cases ha : a = k
  · subst ha; simpa using hx
  · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha; simpa using hf a'

private lemma insertNth_inj {V : Type*} {n : ℕ} (k : Fin (n + 1)) {x : V} {f : Fin n → V}
    (hx : ∀ a, f a ≠ x) (hf : Function.Injective f) :
    Function.Injective (Fin.insertNth k x f : Fin (n + 1) → V) := fun a₁ a₂ ha ↦ by
  by_cases ha₁ : a₁ = k <;> by_cases ha₂ : a₂ = k
  · exact ha₁.trans ha₂.symm
  · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha₂; rw [ha₁] at ha
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at ha
    exact absurd ha.symm (hx b)
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha₁; rw [ha₂] at ha
    simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at ha
    exact absurd ha (hx a)
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha₁; obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha₂
    simp only [Fin.insertNth_apply_succAbove] at ha; exact congrArg k.succAbove (hf ha)

private lemma insertNth_ne {V : Type*} {n m : ℕ} (k : Fin (n + 1)) {x : V} {f : Fin n → V}
    {g : Fin m → V} (hx : ∀ b, x ≠ g b) (hfg : ∀ a b, f a ≠ g b) (a : Fin (n + 1)) (b : Fin m) :
    (Fin.insertNth k x f : Fin (n + 1) → V) a ≠ g b := by
  by_cases ha : a = k
  · subst ha; simpa using hx b
  · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha; simpa using hfg a' b

private lemma card_sdiff_union_image {V : Type*} [DecidableEq V] {n m : ℕ}
    {f : Fin n → V} {g : Fin m → V} {s : Finset V} (hf_inj : Function.Injective f)
    (hg_inj : Function.Injective g) (hfg : ∀ a b, f a ≠ g b) (hf_mem : ∀ a, f a ∈ s)
    (hg_mem : ∀ b, g b ∈ s) :
    (#(s \ (Finset.univ.image f ∪ Finset.univ.image g)) : ℤ) = (#s : ℤ) - ((n + m : ℕ) : ℤ) := by
  have hsub : Finset.univ.image f ∪ Finset.univ.image g ⊆ s := Finset.union_subset
    (Finset.image_subset_iff.mpr fun a _ ↦ hf_mem a)
    (Finset.image_subset_iff.mpr fun b _ ↦ hg_mem b)
  have hdisj : Disjoint (Finset.univ.image f) (Finset.univ.image g) :=
    Finset.disjoint_left.mpr fun _ hf hg ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hg; exact hfg a b hb.symm
  have hU : #(Finset.univ.image f ∪ Finset.univ.image g) = n + m := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf_inj,
      Finset.card_image_of_injective _ hg_inj, Finset.card_fin, Finset.card_fin]
  rw [Finset.card_sdiff_of_subset hsub, hU, Int.ofNat_sub (hU ▸ Finset.card_le_card hsub)]

end FinHelpers

section CombinatorialBijection

private structure ValidTuple {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j : V) (ℓ c r : ℕ) where
  u : Fin ℓ → V
  w : Fin c → V
  z : Fin r → V
  u_mem : ∀ a, u a ∈ (G.neighborFinset i).erase j
  w_mem : ∀ b, w b ∈ G.neighborFinset i ∩ G.neighborFinset j
  z_mem : ∀ d, z d ∈ (G.neighborFinset j).erase i
  u_inj : Function.Injective u
  w_inj : Function.Injective w
  z_inj : Function.Injective z
  uw_ne : ∀ a b, u a ≠ w b
  uz_ne : ∀ a d, u a ≠ z d
  wz_ne : ∀ b d, w b ≠ z d

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma validTuple_ext {i j : V} {ℓ c r : ℕ} {t₁ t₂ : ValidTuple G i j ℓ c r}
    (hu : t₁.u = t₂.u) (hw : t₁.w = t₂.w) (hz : t₁.z = t₂.z) : t₁ = t₂ := by
  cases t₁; cases t₂; simp only at hu hw hz; subst hu hw hz; rfl

private instance instFiniteValidTuple (i j : V) (ℓ c r : ℕ) : Finite (ValidTuple G i j ℓ c r) :=
  Finite.of_injective (fun t ↦ (t.u, t.w, t.z)) fun _ _ h ↦ validTuple_ext
    (congrArg Prod.fst h) (congrArg (Prod.fst ∘ Prod.snd) h) (congrArg (Prod.snd ∘ Prod.snd) h)

private noncomputable instance instFintypeValidTuple (i j : V) (ℓ c r : ℕ) :
    Fintype (ValidTuple G i j ℓ c r) := Fintype.ofFinite _

private lemma mem_erase_inter_l {i j x : V}
    (hx : x ∈ G.neighborFinset i ∩ G.neighborFinset j) : x ∈ (G.neighborFinset i).erase j := by
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx
  exact Finset.mem_erase.mpr
    ⟨G.ne_of_adj hx.2.symm, (SimpleGraph.mem_neighborFinset G i x).mpr hx.1⟩

private lemma mem_erase_inter_r {i j x : V}
    (hx : x ∈ G.neighborFinset i ∩ G.neighborFinset j) : x ∈ (G.neighborFinset j).erase i := by
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx
  exact Finset.mem_erase.mpr
    ⟨G.ne_of_adj hx.1.symm, (SimpleGraph.mem_neighborFinset G j x).mpr hx.2⟩

private lemma card_validTuple_zero_zero_zero (i j : V) :
    (Nat.card (ValidTuple G i j 0 0 0) : ℤ) = 1 := by
  have : Unique (ValidTuple G i j 0 0 0) :=
    { default := ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun a ↦ Fin.elim0 a, fun b ↦ Fin.elim0 b,
        fun d ↦ Fin.elim0 d, fun a ↦ Fin.elim0 a, fun b ↦ Fin.elim0 b, fun d ↦ Fin.elim0 d,
        fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun b ↦ Fin.elim0 b⟩
      uniq := fun _ ↦ validTuple_ext (funext fun a ↦ Fin.elim0 a)
        (funext fun b ↦ Fin.elim0 b) (funext fun d ↦ Fin.elim0 d) }
  rw [Nat.card_unique]; rfl

private lemma card_validTuple_zero_succ_zero {i j : V} (hij : i ≠ j) (c : ℕ) :
    (Nat.card (ValidTuple G i j 0 (c + 1) 0) : ℤ) =
      (Nat.card (ValidTuple G i j 0 c 0) : ℤ) * (twoHopCountMatrix G i j - (c : ℤ)) := by
  classical
  let equiv : ValidTuple G i j 0 (c + 1) 0 ≃ Σ t : ValidTuple G i j 0 c 0,
      {x : V // x ∈ (G.neighborFinset i ∩ G.neighborFinset j) \ Finset.univ.image t.w} :=
    { toFun := fun t ↦
        ⟨⟨t.u, Fin.init t.w, t.z, t.u_mem, fun b ↦ t.w_mem b.castSucc, t.z_mem, t.u_inj,
           fun _ _ h ↦ Fin.castSucc_inj.mp (t.w_inj h), t.z_inj, fun a ↦ Fin.elim0 a, t.uz_ne,
           fun _ d ↦ Fin.elim0 d⟩,
         ⟨t.w (Fin.last c), Finset.mem_sdiff.mpr ⟨t.w_mem (Fin.last c), fun hm ↦ by
            obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hm
            exact (Fin.castSucc_lt_last b).ne (t.w_inj hb)⟩⟩⟩
      invFun := fun ⟨t, ⟨x, hx⟩⟩ ↦ have hxs := Finset.mem_sdiff.mp hx
        ⟨t.u, Fin.snoc t.w x, t.z, t.u_mem, snoc_mem t.w_mem hxs.1, t.z_mem, t.u_inj,
         snoc_inj t.w_inj hxs.2, t.z_inj, fun a ↦ Fin.elim0 a, t.uz_ne, fun _ d ↦ Fin.elim0 d⟩
      left_inv := fun _ ↦ validTuple_ext rfl (Fin.snoc_init_self _) rfl
      right_inv := fun ⟨t, ⟨x, _⟩⟩ ↦ by
        dsimp only
        refine sigma_subtype_ext (fun t : ValidTuple G i j 0 c 0 ↦
          (G.neighborFinset i ∩ G.neighborFinset j) \ Finset.univ.image t.w) ?_ ?_
        · refine validTuple_ext rfl ?_ rfl; exact init_snoc' t.w x
        · exact snoc_last' t.w x }
  rw [Nat.card_congr equiv]; refine card_sigma_subtype_const fun t ↦ ?_
  have hsub : Finset.univ.image t.w ⊆ G.neighborFinset i ∩ G.neighborFinset j :=
    Finset.image_subset_iff.mpr fun b _ ↦ t.w_mem b
  have himg : #(Finset.univ.image t.w) = c := by
    rw [Finset.card_image_of_injective _ t.w_inj, Finset.card_fin]
  rw [Finset.card_sdiff_of_subset hsub, himg, Int.ofNat_sub (himg ▸ Finset.card_le_card hsub),
    twoHopCountMatrix_offDiag G hij]

private lemma card_validTuple_succ_zero {i j : V} (hij : i ≠ j) (ℓ c : ℕ) :
    (Nat.card (ValidTuple G i j (ℓ + 1) c 0) : ℤ) =
      (Nat.card (ValidTuple G i j ℓ c 0) : ℤ) *
        (leftDegCountMatrix G i j - ((ℓ + c : ℕ) : ℤ)) := by
  classical
  let equiv : ValidTuple G i j (ℓ + 1) c 0 ≃ Σ t : ValidTuple G i j ℓ c 0,
      {x : V // x ∈ ((G.neighborFinset i).erase j) \
        (Finset.univ.image t.u ∪ Finset.univ.image t.w)} :=
    { toFun := fun t ↦
        ⟨⟨Fin.init t.u, t.w, t.z, fun a ↦ t.u_mem a.castSucc, t.w_mem, t.z_mem,
           fun _ _ h ↦ Fin.castSucc_inj.mp (t.u_inj h), t.w_inj, t.z_inj,
           fun a b ↦ t.uw_ne a.castSucc b, fun _ d ↦ Fin.elim0 d, t.wz_ne⟩,
         ⟨t.u (Fin.last ℓ), Finset.mem_sdiff.mpr ⟨t.u_mem (Fin.last ℓ), fun hm ↦ by
            rcases Finset.mem_union.mp hm with hu | hw
            · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hu
              exact (Fin.castSucc_lt_last a).ne (t.u_inj ha)
            · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hw
              exact t.uw_ne (Fin.last ℓ) b hb.symm⟩⟩⟩
      invFun := fun ⟨t, ⟨x, hx⟩⟩ ↦
        have hxs : x ∈ (G.neighborFinset i).erase j ∧ x ∉ Finset.univ.image t.u ∧
            x ∉ Finset.univ.image t.w := by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
          rw [Finset.mem_union, not_or] at h2
          exact ⟨h1, h2⟩
        ⟨Fin.snoc t.u x, t.w, t.z, snoc_mem t.u_mem hxs.1, t.w_mem, t.z_mem,
         snoc_inj t.u_inj hxs.2.1, t.w_inj, t.z_inj,
         snoc_ne t.uw_ne fun b h ↦ hxs.2.2 (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h.symm⟩),
         fun _ d ↦ Fin.elim0 d, t.wz_ne⟩
      left_inv := fun _ ↦ validTuple_ext (Fin.snoc_init_self _) rfl rfl
      right_inv := fun ⟨t, ⟨x, _⟩⟩ ↦ by
        dsimp only
        refine sigma_subtype_ext (fun t : ValidTuple G i j ℓ c 0 ↦
          ((G.neighborFinset i).erase j) \
            (Finset.univ.image t.u ∪ Finset.univ.image t.w)) ?_ ?_
        · refine validTuple_ext ?_ rfl rfl; exact init_snoc' t.u x
        · exact snoc_last' t.u x }
  rw [Nat.card_congr equiv]; refine card_sigma_subtype_const fun t ↦ ?_
  rw [card_sdiff_union_image t.u_inj t.w_inj t.uw_ne t.u_mem
    (fun b ↦ mem_erase_inter_l (t.w_mem b)), leftDegCountMatrix_offDiag G hij]

private noncomputable def overlapTo {i j : V} {ℓ' c r : ℕ}
    (t : ValidTuple G i j (ℓ' + 1) c r) (x : V)
    (hx : x ∈ (((G.neighborFinset j).erase i) \
      (Finset.univ.image t.w ∪ Finset.univ.image t.z)) ∩ Finset.univ.image t.u) :
    Fin (ℓ' + 1) × ValidTuple G i j ℓ' (c + 1) r :=
  have hxi := Finset.mem_inter.mp hx
  have hxs := Finset.mem_sdiff.mp hxi.1
  have hxn : x ∉ Finset.univ.image t.w ∧ x ∉ Finset.univ.image t.z := by
    rw [Finset.mem_union, not_or] at hxs; exact hxs.2
  have hex : ∃ k : Fin (ℓ' + 1), t.u k = x := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hxi.2; exact ⟨k, hk⟩
  let k : Fin (ℓ' + 1) := Classical.choose hex
  have hk : t.u k = x := Classical.choose_spec hex
  have hxmem : x ∈ G.neighborFinset i ∩ G.neighborFinset j := Finset.mem_inter.mpr
    ⟨hk ▸ Finset.mem_of_mem_erase (t.u_mem k), Finset.mem_of_mem_erase hxs.1⟩
  ⟨k, ⟨t.u ∘ k.succAbove, Fin.snoc t.w x, t.z, fun a' ↦ t.u_mem (k.succAbove a'),
    snoc_mem t.w_mem hxmem, t.z_mem, t.u_inj.comp Fin.succAbove_right_injective,
    snoc_inj t.w_inj hxn.1, t.z_inj, ne_snoc (fun a' b ↦ t.uw_ne (k.succAbove a') b) fun a' h ↦
      Fin.succAbove_ne k a' (t.u_inj (h.trans hk.symm)),
    fun a' d ↦ t.uz_ne (k.succAbove a') d, snoc_ne t.wz_ne fun d h ↦
      hxn.2 (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, h.symm⟩)⟩⟩

private def overlapInv {i j : V} {ℓ' c r : ℕ} (k : Fin (ℓ' + 1))
    (t' : ValidTuple G i j ℓ' (c + 1) r) :
    Σ t : ValidTuple G i j (ℓ' + 1) c r,
      {x : V // x ∈ (((G.neighborFinset j).erase i) \
        (Finset.univ.image t.w ∪ Finset.univ.image t.z)) ∩ Finset.univ.image t.u} :=
  let x : V := t'.w (Fin.last c)
  let u : Fin (ℓ' + 1) → V := Fin.insertNth k x t'.u
  have hxw' : ∀ b : Fin c, x ≠ t'.w b.castSucc := fun b h ↦
    (Fin.castSucc_lt_last b).ne.symm (t'.w_inj h)
  have hxz' : ∀ d, x ≠ t'.z d := fun d ↦ t'.wz_ne (Fin.last c) d
  ⟨⟨u, Fin.init t'.w, t'.z, insertNth_mem k (mem_erase_inter_l (t'.w_mem (Fin.last c))) t'.u_mem,
    fun b ↦ t'.w_mem b.castSucc, t'.z_mem, insertNth_inj k (fun a' ↦ t'.uw_ne a' (Fin.last c))
      t'.u_inj, fun _ _ h ↦ Fin.castSucc_inj.mp (t'.w_inj h), t'.z_inj,
    insertNth_ne k hxw' fun a' (b : Fin c) ↦ t'.uw_ne a' b.castSucc,
    insertNth_ne k hxz' t'.uz_ne, fun b d ↦ t'.wz_ne b.castSucc d⟩,
   ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨mem_erase_inter_r (t'.w_mem (Fin.last c)), fun hm ↦ by
        rcases Finset.mem_union.mp hm with hw | hz
        · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hw; exact hxw' b hb.symm
        · obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hz; exact hxz' d hd.symm⟩,
      Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by simp [u]⟩⟩⟩⟩

private lemma card_validTuple_succ_right {i j : V} (hij : i ≠ j) (ℓ c r : ℕ) :
    (Nat.card (ValidTuple G i j ℓ c (r + 1)) : ℤ) =
      (Nat.card (ValidTuple G i j ℓ c r) : ℤ) * (rightDegCountMatrix G i j - ((r + c : ℕ) : ℤ)) -
        (ℓ : ℤ) * (if 0 < ℓ then (Nat.card (ValidTuple G i j (ℓ - 1) (c + 1) r) : ℤ) else 0) := by
  classical
  let A (t : ValidTuple G i j ℓ c r) : Finset V :=
    ((G.neighborFinset j).erase i) \ (Finset.univ.image t.w ∪ Finset.univ.image t.z)
  let equiv1 : ValidTuple G i j ℓ c (r + 1) ≃
      Σ t : ValidTuple G i j ℓ c r, {x : V // x ∈ A t \ Finset.univ.image t.u} :=
    { toFun := fun t ↦
        ⟨⟨t.u, t.w, Fin.init t.z, t.u_mem, t.w_mem, fun d ↦ t.z_mem d.castSucc, t.u_inj,
           t.w_inj, fun _ _ h ↦ Fin.castSucc_inj.mp (t.z_inj h), t.uw_ne,
           fun a d ↦ t.uz_ne a d.castSucc, fun b d ↦ t.wz_ne b d.castSucc⟩,
         ⟨t.z (Fin.last r), Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨t.z_mem (Fin.last r), by
            intro hm; rcases Finset.mem_union.mp hm with hw | hz
            · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hw; exact t.wz_ne b (Fin.last r) hb
            · obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hz
              exact (Fin.castSucc_lt_last d).ne (t.z_inj hd)⟩, fun hu ↦ by
            obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hu; exact t.uz_ne a (Fin.last r) ha⟩⟩⟩
      invFun := fun ⟨t, ⟨x, hx⟩⟩ ↦
        have hx1 : x ∈ (G.neighborFinset j).erase i ∧ x ∉ Finset.univ.image t.w ∧
            x ∉ Finset.univ.image t.z ∧ x ∉ Finset.univ.image t.u := by
          obtain ⟨hxa, hxu⟩ := Finset.mem_sdiff.mp hx; obtain ⟨hxj, hxw⟩ := Finset.mem_sdiff.mp hxa
          rw [Finset.mem_union, not_or] at hxw; exact ⟨hxj, hxw.1, hxw.2, hxu⟩
        ⟨t.u, t.w, Fin.snoc t.z x, t.u_mem, t.w_mem, snoc_mem t.z_mem hx1.1, t.u_inj, t.w_inj,
         snoc_inj t.z_inj hx1.2.2.1, t.uw_ne,
         ne_snoc t.uz_ne fun a h ↦ hx1.2.2.2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h⟩),
         ne_snoc t.wz_ne fun b h ↦ hx1.2.1 (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h⟩)⟩
      left_inv := fun _ ↦ validTuple_ext rfl rfl (Fin.snoc_init_self _)
      right_inv := fun ⟨t, ⟨x, _⟩⟩ ↦ by
        dsimp only
        refine sigma_subtype_ext (fun t ↦ A t \ Finset.univ.image t.u) ?_ ?_
        · refine validTuple_ext rfl rfl ?_; exact init_snoc' t.z x
        · exact snoc_last' t.z x }
  have hA (t : ValidTuple G i j ℓ c r) :
      (#(A t) : ℤ) = rightDegCountMatrix G i j - ((r + c : ℕ) : ℤ) := by
    dsimp only [A]; rw [card_sdiff_union_image t.w_inj t.z_inj t.wz_ne
      (fun b ↦ mem_erase_inter_r (t.w_mem b)) t.z_mem, rightDegCountMatrix_offDiag G hij,
      add_comm c r]
  have hterm (t : ValidTuple G i j ℓ c r) : (#(A t \ Finset.univ.image t.u) : ℤ) =
      (rightDegCountMatrix G i j - ((r + c : ℕ) : ℤ)) - (#(A t ∩ Finset.univ.image t.u) : ℤ) := by
    rw [← hA t]; have := Finset.card_sdiff_add_card_inter (A t) (Finset.univ.image t.u); omega
  rw [Nat.card_congr equiv1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_sigma, Nat.cast_sum]
  simp_rw [Fintype.card_coe]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  congr 1
  cases ℓ with
  | zero => simp
  | succ ℓ' =>
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    let equiv2 : (Σ t : ValidTuple G i j (ℓ' + 1) c r,
        {x : V // x ∈ A t ∩ Finset.univ.image t.u}) ≃
        Fin (ℓ' + 1) × ValidTuple G i j ℓ' (c + 1) r :=
      { toFun := fun ⟨t, ⟨x, hx⟩⟩ ↦ overlapTo t x hx
        invFun := fun ⟨k, t'⟩ ↦ overlapInv k t'
        left_inv := fun ⟨t, ⟨x, hx⟩⟩ ↦ by
          dsimp only [overlapTo, overlapInv]
          have hex : ∃ k : Fin (ℓ' + 1), t.u k = x := by
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2; exact ⟨k, hk⟩
          have hk : t.u (Classical.choose hex) = x := Classical.choose_spec hex
          refine sigma_subtype_ext (fun t ↦ A t ∩ Finset.univ.image t.u) ?_ ?_
          · refine validTuple_ext ?_ ?_ rfl
            · dsimp only; rw [snoc_last']; ext a
              by_cases ha : a = Classical.choose hex
              · subst ha; simpa using hk.symm
              · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha; simp
            · exact init_snoc' t.w x
          · exact snoc_last' t.w x
        right_inv := fun ⟨k, t'⟩ ↦ by
          dsimp only [overlapTo, overlapInv]
          set u : Fin (ℓ' + 1) → V := Fin.insertNth k (t'.w (Fin.last c)) t'.u
          have hchoose : ∀ hex : ∃ k₀ : Fin (ℓ' + 1), u k₀ = t'.w (Fin.last c),
              Classical.choose hex = k := fun hex ↦
            insertNth_inj k (fun a' ↦ t'.uw_ne a' (Fin.last c)) t'.u_inj
              ((Classical.choose_spec hex).trans (by simp))
          refine Prod.ext (hchoose _) (validTuple_ext ?_ (Fin.snoc_init_self t'.w) rfl)
          dsimp only; rw [hchoose _]; ext a'; simp }
    have hcard_eq : (∑ t : ValidTuple G i j (ℓ' + 1) c r, (#(A t ∩ Finset.univ.image t.u) : ℤ)) =
        (Nat.card (Σ t : ValidTuple G i j (ℓ' + 1) c r,
          {x : V // x ∈ A t ∩ Finset.univ.image t.u}) : ℤ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]; simp_rw [Fintype.card_coe]
    rw [hcard_eq, Nat.card_congr equiv2, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul, Nat.card_eq_fintype_card]

private lemma card_validTuple_eq {i j : V} (hij : i ≠ j) (ℓ c r : ℕ) :
    (Nat.card (ValidTuple G i j ℓ c r) : ℤ) = tootsieCountMatrix G false ℓ c r i j := by
  induction r generalizing ℓ c with
  | zero => induction ℓ generalizing c with
    | zero => induction c with
      | zero => rw [card_validTuple_zero_zero_zero, tootsieCountMatrix_false_zero_zero_zero,
          Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hij, sub_zero]
      | succ c ihc => rw [card_validTuple_zero_succ_zero hij c, ihc,
          tootsieCountMatrix_false_zero_succ_zero, hadamard_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    | succ ℓ ihℓ =>
      rw [card_validTuple_succ_zero hij ℓ c, ihℓ c, tootsieCountMatrix_false_succ_zero,
        hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  | succ r ihr =>
    rw [card_validTuple_succ_right hij ℓ c r, ihr ℓ c, tootsieCountMatrix_false_succ_right,
      Matrix.sub_apply, hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one, Matrix.smul_apply, smul_eq_mul]
    congr 2; split_ifs with h
    · exact ihr (ℓ - 1) (c + 1)
    · rfl

private def validTupleEquivHom {i j : V} (hij : i ≠ j) (ℓ c r : ℕ) :
    ValidTuple G i j ℓ c r ≃
      {φ : tootsieRollGraph false ℓ c r →g G //
        Function.Injective φ ∧ φ (Sum.inl false) = i ∧ φ (Sum.inl true) = j} where
  toFun t :=
    have hu (a) : G.Adj i (t.u a) :=
      (SimpleGraph.mem_neighborFinset G i _).mp (Finset.mem_of_mem_erase (t.u_mem a))
    have hw (b) : G.Adj i (t.w b) ∧ G.Adj j (t.w b) := by
      simpa [Finset.mem_inter, SimpleGraph.mem_neighborFinset] using t.w_mem b
    have hz (d) : G.Adj j (t.z d) :=
      (SimpleGraph.mem_neighborFinset G j _).mp (Finset.mem_of_mem_erase (t.z_mem d))
    have hnu (a) : i ≠ t.u a ∧ j ≠ t.u a :=
      ⟨G.ne_of_adj (hu a), (Finset.mem_erase.mp (t.u_mem a)).1.symm⟩
    have hnw (b) : i ≠ t.w b ∧ j ≠ t.w b := ⟨G.ne_of_adj (hw b).1, G.ne_of_adj (hw b).2⟩
    have hnz (d) : i ≠ t.z d ∧ j ≠ t.z d :=
      ⟨(Finset.mem_erase.mp (t.z_mem d)).1.symm, G.ne_of_adj (hz d)⟩
    ⟨{ toFun := fun x ↦ match x with
          | Sum.inl false => i | Sum.inl true => j | Sum.inr (Sum.inl a) => t.u a
          | Sum.inr (Sum.inr (Sum.inl b)) => t.w b | Sum.inr (Sum.inr (Sum.inr d)) => t.z d
       map_rel' := fun {x y} hxy ↦ by
         rcases (tootsieRollGraph_adj_iff false ℓ c r x y).mp hxy with
           ⟨h, _⟩ | ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
           ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
           ⟨d, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
         · cases h
         all_goals first
           | exact hu _ | exact (hu _).symm | exact (hw _).1 | exact (hw _).1.symm
           | exact (hw _).2 | exact (hw _).2.symm | exact hz _ | exact (hz _).symm },
     ⟨by
        intro x y hxy
        rcases x with (b₁ | a₁ | b₁ | d₁) <;> rcases y with (b₂ | a₂ | b₂ | d₂)
        · cases b₁ <;> cases b₂ <;> first | rfl | exact absurd hxy hij | exact absurd hxy.symm hij
        all_goals first
          | exact congrArg (fun a ↦ Sum.inr (Sum.inl a)) (t.u_inj hxy)
          | exact congrArg (fun b ↦ Sum.inr (Sum.inr (Sum.inl b))) (t.w_inj hxy)
          | exact congrArg (fun d ↦ Sum.inr (Sum.inr (Sum.inr d))) (t.z_inj hxy)
          | exact absurd hxy (t.uw_ne _ _) | exact absurd hxy.symm (t.uw_ne _ _)
          | exact absurd hxy (t.uz_ne _ _) | exact absurd hxy.symm (t.uz_ne _ _)
          | exact absurd hxy (t.wz_ne _ _) | exact absurd hxy.symm (t.wz_ne _ _)
          | (cases ‹Bool› <;> first
            | exact absurd hxy (hnu _).1 | exact absurd hxy (hnu _).2
            | exact absurd hxy (hnw _).1 | exact absurd hxy (hnw _).2
            | exact absurd hxy (hnz _).1 | exact absurd hxy (hnz _).2
            | exact absurd hxy.symm (hnu _).1 | exact absurd hxy.symm (hnu _).2
            | exact absurd hxy.symm (hnw _).1 | exact absurd hxy.symm (hnw _).2
            | exact absurd hxy.symm (hnz _).1 | exact absurd hxy.symm (hnz _).2), rfl, rfl⟩⟩
  invFun φ :=
    have hi : φ.1 (Sum.inl false) = i := φ.2.2.1
    have hj : φ.1 (Sum.inl true) = j := φ.2.2.2
    ⟨fun a ↦ φ.1 (Sum.inr (Sum.inl a)), fun b ↦ φ.1 (Sum.inr (Sum.inr (Sum.inl b))),
     fun d ↦ φ.1 (Sum.inr (Sum.inr (Sum.inr d))),
     fun a ↦ Finset.mem_erase.mpr ⟨fun h ↦ absurd (φ.2.1 (h.trans hj.symm)) (by simp),
       (SimpleGraph.mem_neighborFinset G i _).mpr <| by
         simpa [hi] using φ.1.map_rel (tootsieRollGraph_adj_leftLeaf false ℓ c r a)⟩,
     fun b ↦ Finset.mem_inter.mpr
       ⟨(SimpleGraph.mem_neighborFinset G i _).mpr <| by
          simpa [hi] using φ.1.map_rel (tootsieRollGraph_adj_common_left false ℓ c r b),
        (SimpleGraph.mem_neighborFinset G j _).mpr <| by
          simpa [hj] using φ.1.map_rel (tootsieRollGraph_adj_common_right false ℓ c r b)⟩,
     fun d ↦ Finset.mem_erase.mpr ⟨fun h ↦ absurd (φ.2.1 (h.trans hi.symm)) (by simp),
       (SimpleGraph.mem_neighborFinset G j _).mpr <| by
         simpa [hj] using φ.1.map_rel (tootsieRollGraph_adj_rightLeaf false ℓ c r d)⟩,
     fun _ _ h ↦ by simpa using φ.2.1 h, fun _ _ h ↦ by simpa using φ.2.1 h,
     fun _ _ h ↦ by simpa using φ.2.1 h, fun _ _ h ↦ absurd (φ.2.1 h) (by simp),
     fun _ _ h ↦ absurd (φ.2.1 h) (by simp), fun _ _ h ↦ absurd (φ.2.1 h) (by simp)⟩
  left_inv _ := validTuple_ext rfl rfl rfl
  right_inv φ := Subtype.ext <| DFunLike.ext _ _ fun x ↦ by
    rcases x with (b | _ | _ | _); · cases b <;> [exact φ.2.2.1.symm; exact φ.2.2.2.symm]
    all_goals rfl

end Helpers

/-- Exact birooted injective homomorphism count: `tootsieCountMatrix G hasEdge ℓ c r i j` equals
the number of injective homomorphisms `tootsieRollGraph hasEdge ℓ c r →g G` fixing
`(Sum.inl false, Sum.inl true)` to `(i, j)`. -/
theorem tootsieCountMatrix_apply_eq_card_injHom {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hasEdge : Bool) (ℓ c r : ℕ) (i j : V) :
    tootsieCountMatrix G hasEdge ℓ c r i j =
      (Nat.card {φ : tootsieRollGraph hasEdge ℓ c r →g G //
        Function.Injective φ ∧ φ (Sum.inl false) = i ∧ φ (Sum.inl true) = j} : ℤ) := by
  by_cases hij : i = j
  · subst hij; rw [tootsieCountMatrix_diag]
    have : IsEmpty {φ : tootsieRollGraph hasEdge ℓ c r →g G //
        Function.Injective φ ∧ φ (Sum.inl false) = i ∧ φ (Sum.inl true) = i} :=
      ⟨fun ⟨φ, hinj, h0, h1⟩ ↦ absurd (hinj (h0.trans h1.symm)) (by simp)⟩
    simp
  · cases hasEdge
    · rw [← Nat.card_congr (validTupleEquivHom (G := G) hij ℓ c r), card_validTuple_eq hij ℓ c r]
    · rw [tootsieCountMatrix_true, hadamard_apply, SimpleGraph.adjMatrix_apply]
      by_cases hadj : G.Adj i j
      · simp only [hadj, ↓reduceIte, mul_one]
        let equivEdge : {φ : tootsieRollGraph false ℓ c r →g G //
            Function.Injective φ ∧ φ (Sum.inl false) = i ∧ φ (Sum.inl true) = j} ≃
            {φ : tootsieRollGraph true ℓ c r →g G //
              Function.Injective φ ∧ φ (Sum.inl false) = i ∧ φ (Sum.inl true) = j} :=
          { toFun := fun ⟨φ, h⟩ ↦ ⟨⟨φ, fun {x y} hxy ↦ by
              rcases (tootsieRollGraph_adj_iff true ℓ c r x y).mp hxy with
                ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | h'
              · exact h.2.1 ▸ h.2.2 ▸ hadj
              · exact h.2.1 ▸ h.2.2 ▸ hadj.symm
              · exact φ.map_rel ((tootsieRollGraph_adj_iff false ℓ c r x y).mpr (Or.inr h'))⟩, h⟩
            invFun := fun ⟨φ, h⟩ ↦ ⟨⟨φ, fun {x y} hxy ↦ φ.map_rel <| by
              rcases (tootsieRollGraph_adj_iff false ℓ c r x y).mp hxy with ⟨h', _⟩ | h'
              · cases h'
              · exact (tootsieRollGraph_adj_iff true ℓ c r x y).mpr (Or.inr h')⟩, h⟩
            left_inv _ := Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
            right_inv _ := Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl) }
        rw [← Nat.card_congr equivEdge, ← Nat.card_congr (validTupleEquivHom (G := G) hij ℓ c r),
          card_validTuple_eq hij ℓ c r]
      · simp only [hadj, ↓reduceIte, mul_zero]
        have : IsEmpty {φ : tootsieRollGraph true ℓ c r →g G //
            Function.Injective φ ∧ φ (Sum.inl false) = i ∧ φ (Sum.inl true) = j} :=
          ⟨fun ⟨φ, _, h0, h1⟩ ↦ hadj <| h0 ▸ h1 ▸ φ.map_rel (by simp)⟩
        simp

end CombinatorialBijection

/-! ### Total counts, injective density estimator, and unbiasedness (Eqs (33)–(34)) -/

section UnbiasedEstimator

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Equation (33) (`070themethodDataToSBM.tex:49`): total injective homomorphism count
`⟦M^{(ℓ, c, r)}⟧ = ∑ i, ∑ j, M^{(ℓ, c, r)}_{ij}`. -/
def tootsieCountSum (hasEdge : Bool) (ℓ c r : ℕ) : ℤ :=
  ∑ i : V, ∑ j : V, tootsieCountMatrix G hasEdge ℓ c r i j

/-- Definitional unfolding of `tootsieCountSum`. -/
theorem tootsieCountSum_def (hasEdge : Bool) (ℓ c r : ℕ) :
    tootsieCountSum G hasEdge ℓ c r =
      ∑ i : V, ∑ j : V, tootsieCountMatrix G hasEdge ℓ c r i j := (rfl)

/-- Summing all entries of `tootsieCountMatrix G hasEdge ℓ c r` counts all injective
homomorphisms from `tootsieRollGraph hasEdge ℓ c r` into `G` (`070themethodDataToSBM.tex:49`). -/
theorem tootsieCountSum_eq_card_injHom (hasEdge : Bool) (ℓ c r : ℕ) :
    tootsieCountSum G hasEdge ℓ c r =
      (Nat.card {φ : tootsieRollGraph hasEdge ℓ c r →g G // Function.Injective φ} : ℤ) := by
  classical
  have : Finite (tootsieRollGraph hasEdge ℓ c r →g G) :=
    Finite.of_injective _ DFunLike.coe_injective
  let equiv : {φ : tootsieRollGraph hasEdge ℓ c r →g G // Function.Injective φ} ≃
      Σ p : V × V, {φ : tootsieRollGraph hasEdge ℓ c r →g G //
        Function.Injective φ ∧ φ (Sum.inl false) = p.1 ∧ φ (Sum.inl true) = p.2} :=
    { toFun := fun ⟨φ, hφ⟩ ↦ ⟨(φ (Sum.inl false), φ (Sum.inl true)), ⟨φ, hφ, rfl, rfl⟩⟩
      invFun := fun ⟨_, ⟨φ, hφ, _, _⟩⟩ ↦ ⟨φ, hφ⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, rfl, rfl⟩⟩ ↦ rfl }
  rw [tootsieCountSum_def]; simp_rw [tootsieCountMatrix_apply_eq_card_injHom]
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Fintype.sum_prod_type, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Nat.card_eq_fintype_card]

/-- Equation (34) (`070themethodDataToSBM.tex:54`): injective homomorphism density estimator
normalized by the falling factorial `(|V|)_{2 + ℓ + c + r}`. -/
noncomputable def tootsieInjDensity (hasEdge : Bool) (ℓ c r : ℕ) : ℝ :=
  (tootsieCountSum G hasEdge ℓ c r : ℝ) / ((Fintype.card V).descFactorial (2 + ℓ + c + r) : ℝ)

/-- Definitional unfolding of `tootsieInjDensity`. -/
theorem tootsieInjDensity_def (hasEdge : Bool) (ℓ c r : ℕ) :
    tootsieInjDensity G hasEdge ℓ c r = (tootsieCountSum G hasEdge ℓ c r : ℝ) /
      ((Fintype.card V).descFactorial (2 + ℓ + c + r) : ℝ) := (rfl)

/-- `tootsieInjDensity G hasEdge ℓ c r` equals TauCeti's
`TauCeti.DenseGraphLimits.injHomDensity` of `tootsieRollGraph hasEdge ℓ c r` in `G`. -/
theorem tootsieInjDensity_eq_injHomDensity (hasEdge : Bool) (ℓ c r : ℕ) :
    tootsieInjDensity G hasEdge ℓ c r = injHomDensity (tootsieRollGraph hasEdge ℓ c r) G := by
  rw [tootsieInjDensity_def, injHomDensity_def, tootsieCountSum_eq_card_injHom]
  have hcard : Fintype.card (Bool ⊕ Fin ℓ ⊕ Fin c ⊕ Fin r) = 2 + ℓ + c + r := by simp [add_assoc]
  simp only [Int.cast_natCast, hcard]

/-- Unbiasedness of the recursive counting estimator (`070themethodDataToSBM.tex:6,54`): for
`m ≥ 2 + ℓ + c + r`, the expectation of `tootsieInjDensity` under
`sampleGraph (sbmGraphon π hπ₀ hπ₁ B hB hB₀₁) m` equals `sbmHomDensity π B hB`. -/
theorem integral_tootsieInjDensity_sampleGraph_eq_sbmHomDensity
    {K : ℕ} (π : Fin K → ℝ) (hπ₀ : ∀ k, 0 ≤ π k) (hπ₁ : ∑ k, π k = 1)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm)
    (hB₀₁ : ∀ i j, B i j ∈ Set.Icc (0 : ℝ) 1)
    (hasEdge : Bool) (ℓ c r m : ℕ) (hm : 2 + ℓ + c + r ≤ m) :
    ∫ G : SimpleGraph (Fin m),
        (@tootsieInjDensity _ _ _ G (Classical.decRel G.Adj) hasEdge ℓ c r)
        ∂sampleGraph (sbmGraphon π hπ₀ hπ₁ B hB hB₀₁) m =
      sbmHomDensity π B hB (tootsieRollGraph hasEdge ℓ c r) := by
  classical
  have hcard : Fintype.card (Bool ⊕ Fin ℓ ⊕ Fin c ⊕ Fin r) ≤ m := by simpa [add_assoc] using hm
  simp_rw [tootsieInjDensity_eq_injHomDensity]
  rw [integral_injHomDensity_sampleGraph (sbmGraphon π hπ₀ hπ₁ B hB hB₀₁)
    (tootsieRollGraph hasEdge ℓ c r) hcard, homDensity_sbmGraphon]

end UnbiasedEstimator

/-! ### Eq. (31) counterexample on `K₅` (`070themethodDataToSBM.tex:37`) -/

section Eq31Counterexample

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Literal Eq (31) (`070themethodDataToSBM.tex:37`) right-step expression using `r - 1`
in `- ℓ • M^{(ℓ - 1, c + 1, r - 1)}` (for `r ≥ 1`; at `r = 0`, Eq (31) invokes the
out-of-domain index `r - 1 = -1`). -/
def literalRightStep (ℓ c r : ℕ) : Matrix V V ℤ :=
  tootsieCountMatrix G false ℓ c r ⊙
      (rightDegCountMatrix G - ((r + c : ℕ) : ℤ) • Matrix.of fun _ _ ↦ 1) -
    (ℓ : ℤ) • (if 0 < ℓ ∧ 0 < r then tootsieCountMatrix G false (ℓ - 1) (c + 1) (r - 1) else 0)

/-- Definitional unfolding of `literalRightStep`. -/
theorem literalRightStep_def (ℓ c r : ℕ) : literalRightStep G ℓ c r =
    tootsieCountMatrix G false ℓ c r ⊙
        (rightDegCountMatrix G - ((r + c : ℕ) : ℤ) • Matrix.of fun _ _ ↦ 1) -
      (ℓ : ℤ) •
        (if 0 < ℓ ∧ 0 < r then tootsieCountMatrix G false (ℓ - 1) (c + 1) (r - 1) else 0) :=
  (rfl)

private lemma K5_countMatrices_01 :
    twoHopCountMatrix (⊤ : SimpleGraph (Fin 5)) 0 1 = 3 ∧
      leftDegCountMatrix (⊤ : SimpleGraph (Fin 5)) 0 1 = 3 ∧
      rightDegCountMatrix (⊤ : SimpleGraph (Fin 5)) 0 1 = 3 := by
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  rw [twoHopCountMatrix_offDiag _ h01, leftDegCountMatrix_offDiag _ h01,
    rightDegCountMatrix_offDiag _ h01]; decide

private lemma K5_000_01 : tootsieCountMatrix (⊤ : SimpleGraph (Fin 5)) false 0 0 0 0 1 = 1 := by
  rw [tootsieCountMatrix_false_zero_zero_zero]; simp

private lemma K5_010_01 : tootsieCountMatrix (⊤ : SimpleGraph (Fin 5)) false 0 1 0 0 1 = 3 := by
  rw [tootsieCountMatrix_false_zero_succ_zero]
  simp only [hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, K5_000_01, K5_countMatrices_01.1]; norm_num

/-- On `K₅ = ⊤ : SimpleGraph (Fin 5)`, the repaired `(1, 0, 1)` entry at `(0, 1)` equals `6`
(matching the true injective homomorphism count, whereas Eq (31) at `r = 0` invokes an
out-of-domain negative index `r - 1 = -1`). -/
theorem tootsieCountMatrix_K5_1_0_1 :
    tootsieCountMatrix (⊤ : SimpleGraph (Fin 5)) false 1 0 1 0 1 = 6 := by
  have h100 : tootsieCountMatrix (⊤ : SimpleGraph (Fin 5)) false 1 0 0 0 1 = 3 := by
    rw [tootsieCountMatrix_false_succ_zero]
    simp only [hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, K5_000_01, K5_countMatrices_01.2.1]; norm_num
  rw [tootsieCountMatrix_false_succ_succ_right, Nat.zero_add]
  simp only [Matrix.sub_apply, hadamard_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, h100, K5_countMatrices_01.2.2, K5_010_01]; norm_num

/-- On `K₅ = ⊤ : SimpleGraph (Fin 5)`, the repaired `(1, 0, 2)` entry at `(0, 1)` equals `6`. -/
theorem tootsieCountMatrix_K5_1_0_2 :
    tootsieCountMatrix (⊤ : SimpleGraph (Fin 5)) false 1 0 2 0 1 = 6 := by
  have h011 : tootsieCountMatrix (⊤ : SimpleGraph (Fin 5)) false 0 1 1 0 1 = 6 := by
    rw [tootsieCountMatrix_false_zero_succ_right]
    simp only [hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, K5_010_01, K5_countMatrices_01.2.2]; norm_num
  rw [tootsieCountMatrix_false_succ_succ_right, Nat.zero_add]
  simp only [Matrix.sub_apply, hadamard_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, tootsieCountMatrix_K5_1_0_1, K5_countMatrices_01.2.2, h011]; norm_num

/-- Counterexample for literal Eq. (31) (`070themethodDataToSBM.tex:37`): on
`K₅ = ⊤ : SimpleGraph (Fin 5)` at `(ℓ, c, r) = (1, 0, 1)` (computing `(1, 0, 2)` at `(0, 1)`),
the literal formula gives `9`, whereas the true injective homomorphism count (and repaired
recursion) is `6`. -/
theorem literalRightStep_ne_injHomCount_K5 :
    literalRightStep (⊤ : SimpleGraph (Fin 5)) 1 0 1 0 1 ≠
      (Nat.card {φ : tootsieRollGraph false 1 0 2 →g (⊤ : SimpleGraph (Fin 5)) //
        Function.Injective φ ∧ φ (Sum.inl false) = 0 ∧ φ (Sum.inl true) = 1} : ℤ) := by
  have hlit : literalRightStep (⊤ : SimpleGraph (Fin 5)) 1 0 1 0 1 = 9 := by
    rw [literalRightStep_def]
    simp only [Nat.lt_one_iff, pos_of_gt, and_self, ↓reduceIte, Nat.sub_self, Nat.zero_add,
      Matrix.sub_apply, hadamard_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      tootsieCountMatrix_K5_1_0_1, K5_countMatrices_01.2.2, K5_010_01]; norm_num
  rw [hlit, ← tootsieCountMatrix_apply_eq_card_injHom, tootsieCountMatrix_K5_1_0_2]; norm_num

end Eq31Counterexample

end Papers.arxiv_2402_00188
