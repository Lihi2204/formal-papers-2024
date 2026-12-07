module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Jalal Fadili, and Vyacheslav
   Kungurtsev, "The stochastic Ravine accelerated gradient method with general extrapolation
   coefficients", arXiv:2403.04860 (v2), https://arxiv.org/abs/2403.04860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Order.Interval.Finset.Nat

/-!
# Nesterov–Ravine Algorithm Equivalence (`arxiv-2403.04860`)

Algebraic equivalence between Nesterov's accelerated gradient method `(NAG)_{\alpha_k}` and the
Ravine accelerated gradient method `(RAG)_{\gamma_k}` for both deterministic sequences and
pathwise stochastic rollouts `(SNAG)_{\alpha_k}` and `(SRAG)_{\alpha_{k+1}}`, together with the
zero-objective free-oscillation formula and discrete Ravine velocity from Sections 1, 2, and 4 of
Hedy Attouch, Jalal Fadili, and Vyacheslav Kungurtsev, *"The stochastic Ravine accelerated
gradient method with general extrapolation coefficients"* (`arXiv:2403.04860v2`).

## Main declarations

- **Deterministic `(NAG)_{\alpha_k}` and `(RAG)_{\gamma_k}` equivalence (Section 2)**:
  - `Papers.«arxiv-2403.04860».IsNAGSeq`, `Papers.«arxiv-2403.04860».IsRAGSeq`,
    `Papers.«arxiv-2403.04860».IsRAGSeqZero`: sequence predicates for `(NAG)_{\alpha_k}` and
    `(RAG)_{\gamma_k}`.
  - `Papers.«arxiv-2403.04860».nagToRagW`, `Papers.«arxiv-2403.04860».IsNAGSeq.nagToRagW_eq`,
    `Papers.«arxiv-2403.04860».IsNAGSeq.isRAGSeq`: forward equivalence mapping `(NAG)_{\alpha_k}`
    to `(RAG)_{\alpha_{k+1}}`.
  - `Papers.«arxiv-2403.04860».ragToNagX`, `Papers.«arxiv-2403.04860».IsRAGSeqZero.isNAGSeq`,
    `Papers.«arxiv-2403.04860».IsRAGSeq.isNAGSeq_shift`,
    `Papers.«arxiv-2403.04860».IsRAGSeq.nag_of_two_le`: reverse equivalence mapping
    `(RAG)_{\gamma_k}` to `(NAG)_{\gamma_{k-1}}`.
- **Stochastic `(SNAG)_{\alpha_k}` and `(SRAG)_{\alpha_{k+1}}` rollouts (Sections 1 and 4)**:
  - `Papers.«arxiv-2403.04860».snagExtrap`, `Papers.«arxiv-2403.04860».snagGenIter`,
    `Papers.«arxiv-2403.04860».snagIter`, `Papers.«arxiv-2403.04860».snagGenIter_zero_obj`:
    pathwise stochastic Nesterov rollouts and zero-objective product-sum identity.
  - `Papers.«arxiv-2403.04860».sragState`, `Papers.«arxiv-2403.04860».sragIterY`,
    `Papers.«arxiv-2403.04860».sragIterW`: pathwise stochastic Ravine state, iterate, and
    gradient-step sequences.
  - `Papers.«arxiv-2403.04860».srag_to_snagGenIter_succ`,
    `Papers.«arxiv-2403.04860».sragIterY_eq_snagExtrap`: exact pathwise identification between
    `(SRAG)_{\alpha_{k+1}}` and `(SNAG)_{\alpha_k}`.
  - `Papers.«arxiv-2403.04860».ravineVel`: discrete Ravine velocity
    `v_k = (1 / h) • (y_k - y_{k-1})`.

## Source correspondence

From `main.tex` (`arXiv:2403.04860v2`):
- `(RAG)_{\gamma_k}` (`\label{eq:RAGgammak}`, lines 224–230):
  `Papers.«arxiv-2403.04860».IsRAGSeq`, `Papers.«arxiv-2403.04860».IsRAGSeqZero`.
- `(NAG)_{\alpha_k}` (`\label{eq:NAGalphak}`, lines 379–385):
  `Papers.«arxiv-2403.04860».IsNAGSeq`.
- Equivalence between Nesterov and Ravine (`\label{Nest_Ravine}`, lines 424–519):
  `Papers.«arxiv-2403.04860».IsNAGSeq.isRAGSeq`,
  `Papers.«arxiv-2403.04860».IsRAGSeqZero.isNAGSeq`,
  `Papers.«arxiv-2403.04860».IsRAGSeq.isNAGSeq_shift`,
  `Papers.«arxiv-2403.04860».IsRAGSeq.nag_of_two_le`.
- Stochastic `(SNAG)_{\alpha_k}` and zero-objective recursion (`\label{eq:NAGalphakstoch}`,
  lines 770–793): `Papers.«arxiv-2403.04860».snagGenIter`, `Papers.«arxiv-2403.04860».snagIter`,
  `Papers.«arxiv-2403.04860».snagGenIter_zero_obj`.
- Stochastic `(SRAG)_{\alpha_{k+1}}` (`\label{eq:RAGgammakstoch}`, lines 1123–1160):
  `Papers.«arxiv-2403.04860».sragState`, `Papers.«arxiv-2403.04860».sragIterY`,
  `Papers.«arxiv-2403.04860».sragIterW`,
  `Papers.«arxiv-2403.04860».srag_to_snagGenIter_succ`,
  `Papers.«arxiv-2403.04860».sragIterY_eq_snagExtrap`.
- Discrete velocity (`\label{def:vk}`, lines 1236–1240):
  `Papers.«arxiv-2403.04860».ravineVel`.

-/

public section

noncomputable section

namespace Papers.arxiv_2403_04860

section AlgebraicSequences

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Extrapolation step `y_k = x_k + α_k • (x_k - x_{k-1})` for `k ≥ 1`, defaulting to `x 0` at
`k = 0`. -/
def snagExtrap (α : ℕ → ℝ) (x : ℕ → H) (k : ℕ) : H :=
  if k = 0 then x 0 else x k + α k • (x k - x (k - 1))

theorem snagExtrap_def (α : ℕ → ℝ) (x : ℕ → H) (k : ℕ) :
    snagExtrap α x k = if k = 0 then x 0 else x k + α k • (x k - x (k - 1)) := by
  rfl

@[simp, grind =]
theorem snagExtrap_zero (α : ℕ → ℝ) (x : ℕ → H) : snagExtrap α x 0 = x 0 := by
  simp [snagExtrap]

@[simp, grind =]
theorem snagExtrap_succ (α : ℕ → ℝ) (x : ℕ → H) (k : ℕ) :
    snagExtrap α x (k + 1) = x (k + 1) + α (k + 1) • (x (k + 1) - x k) := by
  simp [snagExtrap]

/-- Extrapolation formula `snagExtrap α x k = x k + α k • (x k - x (k - 1))` for all `k ≥ 1`. -/
theorem snagExtrap_of_one_le (α : ℕ → ℝ) (x : ℕ → H) {k : ℕ} (hk : 1 ≤ k) :
    snagExtrap α x k = x k + α k • (x k - x (k - 1)) := by
  have hk0 : k ≠ 0 := by omega
  simp [snagExtrap, hk0]

/-- Discrete Ravine velocity `v_k = (1 / h) • (y_k - y_{k-1})`. -/
def ravineVel (h : ℝ) (y : ℕ → H) (k : ℕ) : H :=
  (1 / h) • (y k - y (k - 1))

theorem ravineVel_def (h : ℝ) (y : ℕ → H) :
    ravineVel h y = fun k ↦ (1 / h) • (y k - y (k - 1)) := by
  rfl

@[simp, grind =]
theorem ravineVel_apply (h : ℝ) (y : ℕ → H) (k : ℕ) :
    ravineVel h y k = (1 / h) • (y k - y (k - 1)) := by
  rfl

end AlgebraicSequences

section HilbertAlgorithms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Deterministic `(NAG)_{\alpha_k}` and `(RAG)_{\gamma_k}` equivalence -/

/-- Sequence predicate for the deterministic Nesterov accelerated gradient method
`(NAG)_{\alpha_k}`: for every `k ≥ 1`, `y_k = x_k + α_k (x_k - x_{k-1})` and
`x_{k+1} = y_k - s_k ∇f(y_k)`. -/
def IsNAGSeq (f : H → ℝ) (s α : ℕ → ℝ) (x y : ℕ → H) : Prop :=
  ∀ k ≥ 1, y k = x k + α k • (x k - x (k - 1)) ∧ x (k + 1) = y k - s k • gradient f (y k)

theorem isNAGSeq_def (f : H → ℝ) (s α : ℕ → ℝ) (x y : ℕ → H) :
    IsNAGSeq f s α x y ↔
      ∀ k ≥ 1, y k = x k + α k • (x k - x (k - 1)) ∧ x (k + 1) = y k - s k • gradient f (y k) :=
  Iff.rfl

@[simp, grind =]
theorem isNAGSeq_iff (f : H → ℝ) (s α : ℕ → ℝ) (x y : ℕ → H) :
    IsNAGSeq f s α x y ↔
      ∀ k ≥ 1, y k = x k + α k • (x k - x (k - 1)) ∧ x (k + 1) = y k - s k • gradient f (y k) :=
  Iff.rfl

/-- Sequence predicate for the deterministic Ravine accelerated gradient method
`(RAG)_{\gamma_k}` for `k ≥ 1`: `w_k = y_k - s_k ∇f(y_k)` and
`y_{k+1} = w_k + γ_k (w_k - w_{k-1})`. -/
def IsRAGSeq (f : H → ℝ) (s γ : ℕ → ℝ) (y w : ℕ → H) : Prop :=
  (∀ k ≥ 1, w k = y k - s k • gradient f (y k)) ∧
    ∀ k ≥ 1, y (k + 1) = w k + γ k • (w k - w (k - 1))

theorem isRAGSeq_def (f : H → ℝ) (s γ : ℕ → ℝ) (y w : ℕ → H) :
    IsRAGSeq f s γ y w ↔
      (∀ k ≥ 1, w k = y k - s k • gradient f (y k)) ∧
        ∀ k ≥ 1, y (k + 1) = w k + γ k • (w k - w (k - 1)) :=
  Iff.rfl

@[simp, grind =]
theorem isRAGSeq_iff (f : H → ℝ) (s γ : ℕ → ℝ) (y w : ℕ → H) :
    IsRAGSeq f s γ y w ↔
      (∀ k ≥ 1, w k = y k - s k • gradient f (y k)) ∧
        ∀ k ≥ 1, y (k + 1) = w k + γ k • (w k - w (k - 1)) :=
  Iff.rfl

/-- Gradient-step equation `w k = y k - s k • gradient f (y k)` extracted from `IsRAGSeq`. -/
theorem IsRAGSeq.w_eq {f : H → ℝ} {s γ : ℕ → ℝ} {y w : ℕ → H}
    (h : IsRAGSeq f s γ y w) {k : ℕ} (hk : 1 ≤ k) :
    w k = y k - s k • gradient f (y k) :=
  h.1 k hk

/-- Extrapolation equation `y (k + 1) = w k + γ k • (w k - w (k - 1))` extracted from
`IsRAGSeq`. -/
theorem IsRAGSeq.y_succ {f : H → ℝ} {s γ : ℕ → ℝ} {y w : ℕ → H}
    (h : IsRAGSeq f s γ y w) {k : ℕ} (hk : 1 ≤ k) :
    y (k + 1) = w k + γ k • (w k - w (k - 1)) :=
  h.2 k hk

/-- Sequence predicate for `(RAG)_{\gamma_k}` starting at `k = 0` with initial auxiliary state
`w_init`: `w_k = y_k - s_k ∇f(y_k)` for all `k`, `y_1 = w_0 + γ_0 (w_0 - w_init)`, and
`y_{k+1} = w_k + γ_k (w_k - w_{k-1})` for all `k ≥ 1`. -/
def IsRAGSeqZero (f : H → ℝ) (s γ : ℕ → ℝ) (w_init : H) (y w : ℕ → H) : Prop :=
  (∀ k, w k = y k - s k • gradient f (y k)) ∧
    y 1 = w 0 + γ 0 • (w 0 - w_init) ∧
    ∀ k ≥ 1, y (k + 1) = w k + γ k • (w k - w (k - 1))

theorem isRAGSeqZero_def (f : H → ℝ) (s γ : ℕ → ℝ) (w_init : H) (y w : ℕ → H) :
    IsRAGSeqZero f s γ w_init y w ↔
      (∀ k, w k = y k - s k • gradient f (y k)) ∧
        y 1 = w 0 + γ 0 • (w 0 - w_init) ∧
        ∀ k ≥ 1, y (k + 1) = w k + γ k • (w k - w (k - 1)) :=
  Iff.rfl

@[simp, grind =]
theorem isRAGSeqZero_iff (f : H → ℝ) (s γ : ℕ → ℝ) (w_init : H) (y w : ℕ → H) :
    IsRAGSeqZero f s γ w_init y w ↔
      (∀ k, w k = y k - s k • gradient f (y k)) ∧
        y 1 = w 0 + γ 0 • (w 0 - w_init) ∧
        ∀ k ≥ 1, y (k + 1) = w k + γ k • (w k - w (k - 1)) :=
  Iff.rfl

/-- A zero-indexed Ravine sequence also satisfies the `k ≥ 1` Ravine relation. -/
theorem IsRAGSeqZero.isRAGSeq {f : H → ℝ} {s γ : ℕ → ℝ} {w_init : H} {y w : ℕ → H}
    (h : IsRAGSeqZero f s γ w_init y w) : IsRAGSeq f s γ y w :=
  ⟨fun k _ ↦ h.1 k, h.2.2⟩

/-- Auxiliary sequence `w_k` constructed from a Nesterov sequence `(x, y)` via
`w_0 = x_1` and `w_{k+1} = y_{k+1} - s_{k+1} ∇f(y_{k+1})`. -/
def nagToRagW (f : H → ℝ) (s : ℕ → ℝ) (x y : ℕ → H) : ℕ → H
  | 0 => x 1
  | k + 1 => y (k + 1) - s (k + 1) • gradient f (y (k + 1))

@[simp, grind =]
theorem nagToRagW_zero (f : H → ℝ) (s : ℕ → ℝ) (x y : ℕ → H) :
    nagToRagW f s x y 0 = x 1 := by
  rfl

@[simp, grind =]
theorem nagToRagW_succ (f : H → ℝ) (s : ℕ → ℝ) (x y : ℕ → H) (k : ℕ) :
    nagToRagW f s x y (k + 1) = y (k + 1) - s (k + 1) • gradient f (y (k + 1)) := by
  rfl

/-- For a `(NAG)_{\alpha_k}` sequence `(x, y)`, the transformed sequence `nagToRagW` agrees with
the shifted iterate `k ↦ x (k + 1)`. -/
theorem IsNAGSeq.nagToRagW_eq {f : H → ℝ} {s α : ℕ → ℝ} {x y : ℕ → H}
    (h : IsNAGSeq f s α x y) (k : ℕ) : nagToRagW f s x y k = x (k + 1) := by
  cases k with
  | zero => rfl
  | succ m => exact (h (m + 1) (Nat.le_add_left 1 m)).2.symm

/-- If `(x, y)` satisfies `(NAG)_{\alpha_k}`, then `(y, nagToRagW f s x y)` satisfies
`(RAG)_{\alpha_{k+1}}`. -/
theorem IsNAGSeq.isRAGSeq {f : H → ℝ} {s α : ℕ → ℝ} {x y : ℕ → H}
    (h : IsNAGSeq f s α x y) :
    IsRAGSeq f s (fun k ↦ α (k + 1)) y (nagToRagW f s x y) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl
  · intro k _
    have hy : y (k + 1) = x (k + 1) + α (k + 1) • (x (k + 1) - x k) :=
      (h (k + 1) (Nat.le_add_left 1 k)).1
    have hw1 : nagToRagW f s x y k = x (k + 1) := h.nagToRagW_eq k
    have hw0 : nagToRagW f s x y (k - 1) = x k := by
      have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel ‹1 ≤ k›
      simpa [hk1] using h.nagToRagW_eq (k - 1)
    rw [hy, hw1, hw0]

/-- Nesterov iterate sequence `x_k` constructed from a Ravine sequence via `x_0 = w_init` and
`x_{k+1} = y_k - s_k ∇f(y_k)`. -/
def ragToNagX (f : H → ℝ) (s : ℕ → ℝ) (w_init : H) (y : ℕ → H) : ℕ → H
  | 0 => w_init
  | k + 1 => y k - s k • gradient f (y k)

@[simp, grind =]
theorem ragToNagX_zero (f : H → ℝ) (s : ℕ → ℝ) (w_init : H) (y : ℕ → H) :
    ragToNagX f s w_init y 0 = w_init := by
  rfl

@[simp, grind =]
theorem ragToNagX_succ (f : H → ℝ) (s : ℕ → ℝ) (w_init : H) (y : ℕ → H) (k : ℕ) :
    ragToNagX f s w_init y (k + 1) = y k - s k • gradient f (y k) := by
  rfl

/-- For a zero-indexed `(RAG)_{\gamma_k}` sequence `(y, w)`, the shifted iterate
`ragToNagX f s w_init y (k + 1)` equals `w k`. -/
theorem IsRAGSeqZero.ragToNagX_succ_eq {f : H → ℝ} {s γ : ℕ → ℝ} {w_init : H} {y w : ℕ → H}
    (h : IsRAGSeqZero f s γ w_init y w) (k : ℕ) :
    ragToNagX f s w_init y (k + 1) = w k :=
  (h.1 k).symm

/-- If `(y, w)` satisfies `IsRAGSeqZero` with initial state `w_init`, then
`(ragToNagX f s w_init y, y)` satisfies `(NAG)_{\gamma_{k-1}}`. -/
theorem IsRAGSeqZero.isNAGSeq {f : H → ℝ} {s γ : ℕ → ℝ} {w_init : H} {y w : ℕ → H}
    (h : IsRAGSeqZero f s γ w_init y w) :
    IsNAGSeq f s (fun k ↦ γ (k - 1)) (ragToNagX f s w_init y) y := by
  intro k hk
  refine ⟨?_, rfl⟩
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [h.ragToNagX_succ_eq 0, ragToNagX_zero]
      exact h.2.1
    | succ n =>
      have hn : 1 ≤ n + 1 := Nat.le_add_left 1 n
      simp only [Nat.add_sub_cancel]
      rw [h.ragToNagX_succ_eq (n + 1), h.ragToNagX_succ_eq n]
      exact h.2.2 (n + 1) hn

/-- Shifting `y` and `s` by one converts any `(RAG)_{\gamma_k}` sequence `(y, w)` into a
`(NAG)_{\gamma_k}` sequence `(w, fun k ↦ y (k + 1))`. -/
theorem IsRAGSeq.isNAGSeq_shift {f : H → ℝ} {s γ : ℕ → ℝ} {y w : ℕ → H}
    (h : IsRAGSeq f s γ y w) :
    IsNAGSeq f (fun k ↦ s (k + 1)) γ w (fun k ↦ y (k + 1)) := by
  intro k hk
  exact ⟨h.2 k hk, h.1 (k + 1) (Nat.le_add_left 1 k)⟩

/-- Direct unshifted `k ≥ 2` `(NAG)_{\gamma_{k-1}}` relations for a `(RAG)_{\gamma_k}` sequence
`(y, w)`. -/
theorem IsRAGSeq.nag_of_two_le {f : H → ℝ} {s γ : ℕ → ℝ} {y w : ℕ → H}
    (h : IsRAGSeq f s γ y w) :
    ∀ k ≥ 2,
      y k = w (k - 1) + γ (k - 1) • (w (k - 1) - w (k - 2)) ∧
        w k = y k - s k • gradient f (y k) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨?_, h.1 (m + 2) (by omega)⟩
  simpa using h.2 (m + 1) (Nat.le_add_left 1 m)

/-! ### Stochastic `(SNAG)_{\alpha_k}` and `(SRAG)_{\alpha_{k+1}}` rollouts -/

/-- Pathwise rollout of the stochastic Nesterov accelerated gradient method `(SNAG)_{\alpha_k}`
with general initial states `x₀` and `x₁` and gradient noise `e`. -/
def snagGenIter (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (x₀ x₁ : H) : ℕ → H
  | 0 => x₀
  | 1 => x₁
  | k + 2 =>
    let yk1 :=
      snagGenIter f s α e x₀ x₁ (k + 1) +
        α (k + 1) • (snagGenIter f s α e x₀ x₁ (k + 1) - snagGenIter f s α e x₀ x₁ k)
    yk1 - s (k + 1) • (gradient f yk1 + e (k + 1))

@[simp, grind =]
theorem snagGenIter_zero (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (x₀ x₁ : H) :
    snagGenIter f s α e x₀ x₁ 0 = x₀ := by
  rfl

@[simp, grind =]
theorem snagGenIter_one (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (x₀ x₁ : H) :
    snagGenIter f s α e x₀ x₁ 1 = x₁ := by
  rfl

/-- Recurrence step for `snagGenIter` at every index `k ≥ 1`. -/
theorem snagGenIter_succ_of_one_le {f : H → ℝ} {s α : ℕ → ℝ} {e : ℕ → H} {x₀ x₁ : H}
    {k : ℕ} (hk : 1 ≤ k) :
    snagGenIter f s α e x₀ x₁ (k + 1) =
      snagExtrap α (snagGenIter f s α e x₀ x₁) k -
        s k • (gradient f (snagExtrap α (snagGenIter f s α e x₀ x₁) k) + e k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [snagGenIter, snagExtrap_succ]

/-- Explicit `k + 2` recurrence equation for `snagGenIter`. -/
theorem snagGenIter_succ_succ (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (x₀ x₁ : H) (k : ℕ) :
    snagGenIter f s α e x₀ x₁ (k + 2) =
      snagExtrap α (snagGenIter f s α e x₀ x₁) (k + 1) -
        s (k + 1) • (gradient f (snagExtrap α (snagGenIter f s α e x₀ x₁) (k + 1)) + e (k + 1)) :=
  snagGenIter_succ_of_one_le (Nat.le_add_left 1 k)

/-- Free-oscillation explicit product-sum formula when `f = 0` and `e = 0`: for every `k ≥ 1`,
`snagGenIter 0 s α 0 x₀ x₁ k = x₁ + (∑ i ∈ Finset.Ico 1 k, ∏ j ∈ Finset.Icc 1 i, α j) • (x₁ - x₀)`.
-/
theorem snagGenIter_zero_obj (s α : ℕ → ℝ) (x₀ x₁ : H) :
    ∀ {k : ℕ}, 1 ≤ k →
      snagGenIter 0 s α 0 x₀ x₁ k =
        x₁ + (∑ i ∈ Finset.Ico 1 k, ∏ j ∈ Finset.Icc 1 i, α j) • (x₁ - x₀) := by
  have hgrad0 : ∀ y : H, gradient (0 : H → ℝ) y = 0 := fun y ↦ by
    change gradient (fun _ : H ↦ (0 : ℝ)) y = 0
    rw [gradient, fderiv_const_apply (0 : ℝ), map_zero]
  have hstep_diff : ∀ m : ℕ,
      snagGenIter 0 s α 0 x₀ x₁ (m + 1) - snagGenIter 0 s α 0 x₀ x₁ m =
        (∏ j ∈ Finset.Icc 1 m, α j) • (x₁ - x₀) := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [snagGenIter_succ_of_one_le (Nat.le_add_left 1 n), snagExtrap_succ, hgrad0]
      simp only [Pi.zero_apply, add_zero, smul_zero, sub_zero, add_sub_cancel_left, ih, smul_smul]
      have hprod : α (n + 1) * ∏ j ∈ Finset.Icc 1 n, α j = ∏ j ∈ Finset.Icc 1 (n + 1), α j := by
        rw [← Finset.prod_insert (a := n + 1)]
        · congr 1
          ext j
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
        · simp
      rw [hprod]
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ n ih =>
    have h1 : 1 + (n + 1) = (1 + n) + 1 := by omega
    rw [h1, Finset.sum_Ico_succ_top (Nat.le_add_right 1 n), add_smul, ← add_assoc,
      ← ih (Nat.le_add_right 1 n)]
    have hdiff := hstep_diff (1 + n)
    rw [eq_add_of_sub_eq' hdiff, add_comm]

/-- Pathwise rollout of `(SNAG)_{\alpha_k}` initialized with `x₁ = x₀`. -/
def snagIter (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (x₀ : H) : ℕ → H :=
  snagGenIter f s α e x₀ x₀

theorem snagIter_def (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (x₀ : H) :
    snagIter f s α e x₀ = snagGenIter f s α e x₀ x₀ := by
  rfl

@[simp, grind =]
theorem snagIter_zero (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (x₀ : H) :
    snagIter f s α e x₀ 0 = x₀ := by
  rfl

@[simp, grind =]
theorem snagIter_one (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (x₀ : H) :
    snagIter f s α e x₀ 1 = x₀ := by
  rfl

/-- Recurrence step for `snagIter` at every index `k ≥ 1`. -/
theorem snagIter_succ_of_one_le {f : H → ℝ} {s α : ℕ → ℝ} {e : ℕ → H} {x₀ : H}
    {k : ℕ} (hk : 1 ≤ k) :
    snagIter f s α e x₀ (k + 1) =
      snagExtrap α (snagIter f s α e x₀) k -
        s k • (gradient f (snagExtrap α (snagIter f s α e x₀) k) + e k) :=
  snagGenIter_succ_of_one_le hk

/-- State pair `(y_k, w_{k-1})` for the stochastic Ravine accelerated gradient method
`(SRAG)_{\alpha_{k+1}}`, initialized at `(y₀, y₀)` (`w_{-1} = y₀`). -/
def sragState (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (y₀ : H) : ℕ → H × H
  | 0 => (y₀, y₀)
  | k + 1 =>
    let yk := (sragState f s α e y₀ k).1
    let wPrev := (sragState f s α e y₀ k).2
    let wk := yk - s k • (gradient f yk + e k)
    (wk + α (k + 1) • (wk - wPrev), wk)

@[simp, grind =]
theorem sragState_zero (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (y₀ : H) :
    sragState f s α e y₀ 0 = (y₀, y₀) := by
  rfl

/-- Iterate sequence `y_k` of the stochastic Ravine rollout `(SRAG)_{\alpha_{k+1}}`. -/
def sragIterY (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (y₀ : H) (k : ℕ) : H :=
  (sragState f s α e y₀ k).1

theorem sragIterY_def (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (y₀ : H) (k : ℕ) :
    sragIterY f s α e y₀ k = (sragState f s α e y₀ k).1 := by
  rfl

@[simp, grind =]
theorem sragIterY_zero (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (y₀ : H) :
    sragIterY f s α e y₀ 0 = y₀ := by
  rfl

/-- Gradient-step sequence `w_k = y_k - s_k (∇f(y_k) + e_k)` of the stochastic Ravine rollout
`(SRAG)_{\alpha_{k+1}}`. -/
def sragIterW (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (y₀ : H) (k : ℕ) : H :=
  sragIterY f s α e y₀ k - s k • (gradient f (sragIterY f s α e y₀ k) + e k)

theorem sragIterW_def (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (y₀ : H) (k : ℕ) :
    sragIterW f s α e y₀ k =
      sragIterY f s α e y₀ k - s k • (gradient f (sragIterY f s α e y₀ k) + e k) := by
  rfl

@[simp, grind =]
theorem sragState_succ_snd (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (y₀ : H) (k : ℕ) :
    (sragState f s α e y₀ (k + 1)).2 = sragIterW f s α e y₀ k := by
  rfl

/-- First extrapolation step `y_1 = w_0 + α_1 (w_0 - y_0)` of `(SRAG)_{\alpha_{k+1}}`. -/
theorem sragIterY_one (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (y₀ : H) :
    sragIterY f s α e y₀ 1 =
      sragIterW f s α e y₀ 0 + α 1 • (sragIterW f s α e y₀ 0 - y₀) := by
  rfl

/-- Extrapolation step `y_{k+2} = w_{k+1} + α_{k+2} (w_{k+1} - w_k)` of `(SRAG)_{\alpha_{k+1}}`. -/
theorem sragIterY_succ_succ (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (y₀ : H) (k : ℕ) :
    sragIterY f s α e y₀ (k + 2) =
      sragIterW f s α e y₀ (k + 1) +
        α (k + 2) • (sragIterW f s α e y₀ (k + 1) - sragIterW f s α e y₀ k) := by
  rfl

private theorem srag_to_snagGenIter_pair (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (y₀ : H) :
    ∀ k : ℕ,
      snagGenIter f s α e y₀ (sragIterW f s α e y₀ 0) (k + 1) = sragIterW f s α e y₀ k ∧
        snagGenIter f s α e y₀ (sragIterW f s α e y₀ 0) (k + 2) = sragIterW f s α e y₀ (k + 1) := by
  intro k
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    rw [snagGenIter_succ_of_one_le le_rfl, snagExtrap_succ, snagGenIter_zero,
      snagGenIter_one, ← sragIterY_one, ← sragIterW_def]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [snagGenIter_succ_of_one_le (Nat.le_add_left 1 (m + 1))]
    have hy : snagExtrap α (snagGenIter f s α e y₀ (sragIterW f s α e y₀ 0)) (m + 2) =
        sragIterY f s α e y₀ (m + 2) := by
      rw [snagExtrap_succ, ih.2, ih.1, sragIterY_succ_succ]
    rw [hy, ← sragIterW_def]

/-- Exact pathwise identification of `w_k` in `(SRAG)_{\alpha_{k+1}}` with `x_{k+1}` in
`(SNAG)_{\alpha_k}` started from `(x₀, x₁) = (y₀, w₀)`. -/
theorem srag_to_snagGenIter_succ {f : H → ℝ} {s α : ℕ → ℝ} {e : ℕ → H} {y₀ : H} (k : ℕ) :
    snagGenIter f s α e y₀ (sragIterW f s α e y₀ 0) (k + 1) = sragIterW f s α e y₀ k :=
  (srag_to_snagGenIter_pair f s α e y₀ k).1

/-- Exact pathwise identification of `y_k` (`k ≥ 1`) in `(SRAG)_{\alpha_{k+1}}` with the
extrapolation sequence of `(SNAG)_{\alpha_k}` started from `(x₀, x₁) = (y₀, w₀)`. -/
theorem sragIterY_eq_snagExtrap {f : H → ℝ} {s α : ℕ → ℝ} {e : ℕ → H} {y₀ : H}
    {k : ℕ} (hk : 1 ≤ k) :
    sragIterY f s α e y₀ k =
      snagExtrap α (snagGenIter f s α e y₀ (sragIterW f s α e y₀ 0)) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero =>
    rw [sragIterY_one, snagExtrap_succ, snagGenIter_zero, snagGenIter_one]
  | succ n =>
    rw [sragIterY_succ_succ, snagExtrap_succ, srag_to_snagGenIter_succ, srag_to_snagGenIter_succ]

/-- With zero noise (`e = 0`), `snagGenIter` and its extrapolation sequence satisfy `IsNAGSeq`. -/
theorem isNAGSeq_snagGenIter_of_zero (f : H → ℝ) (s α : ℕ → ℝ) (x₀ x₁ : H) :
    IsNAGSeq f s α (snagGenIter f s α 0 x₀ x₁)
      (snagExtrap α (snagGenIter f s α 0 x₀ x₁)) := by
  intro k hk
  refine ⟨?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [snagExtrap_succ, Nat.add_sub_cancel]
  · simp [snagGenIter_succ_of_one_le hk]

/-- With zero noise (`e = 0`), `(sragIterY, sragIterW)` satisfies `IsRAGSeqZero` with initial
state `y₀` and extrapolation coefficients `fun k ↦ α (k + 1)`. -/
theorem isRAGSeqZero_sragIter_of_zero (f : H → ℝ) (s α : ℕ → ℝ) (y₀ : H) :
    IsRAGSeqZero f s (fun k ↦ α (k + 1)) y₀ (sragIterY f s α 0 y₀)
      (sragIterW f s α 0 y₀) := by
  refine ⟨fun k ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · simp [sragIterW_def]
  · exact sragIterY_one f s α 0 y₀
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact sragIterY_succ_succ f s α 0 y₀ m

end HilbertAlgorithms

end Papers.arxiv_2403_04860
