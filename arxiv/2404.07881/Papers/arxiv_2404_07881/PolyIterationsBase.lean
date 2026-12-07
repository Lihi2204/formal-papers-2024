module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.Prelims
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Combinatorial Walks and Traversal Counting for $\mathrm{poly}(n)$ Iterations

Formalizes the combinatorial walk framework of Section 7 (`poly-iterations.tex`) of Jones and
Pesenti, *"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881v2`):

- **Section 1**: Debiased power iteration (`debiasedPowerIter`, `eq:debiased-power-iteration`),
  non-backtracking walk iteration (`nbMsg`, `nbWalkIter`), and the $t$-path diagram
  (`pathDiagramEval`).
- **Section 2**: Canonical $(q, t)$-traversals (`CanonicalTraversal`, Definition `def:traversal`),
  the sets $\mathcal{W}_t^q$ (`calW`) and $\overline{\mathcal{W}}_t^q$ (`calWBar`), and the exact
  walk-to-canonical-traversal bijection (`walkTupleEquiv`).
- **Section 3**: Excess lower bounds (`traversal_excess_ge_bar`, `traversal_excess_ge`) and
  contracted walk size bound (`size_contracted_le`, Lemma `lem:size-contracted`).
- **Section 4**: Injective compression encoding and traversal counting bound
  (`walk_number_bound_bar`, `walk_number_bound`, Lemma `lem:walk-number`).
-/

public section

noncomputable section

open Finset BigOperators
open scoped Matrix

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Debiased Power Iteration, Non-Backtracking Walks, and $t$-Path -/

/-- Debiased power iteration (`eq:debiased-power-iteration`):
$x_0 = \mathbf{1}$, $x_1 = A \mathbf{1}$, and $x_{t+2} = A x_{t+1} - x_t$. -/
@[expose] def debiasedPowerIter :
    ∀ (_ : ℕ) {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ
  | 0, _, _, _ => 1
  | 1, _, A, i => ∑ j, A i j
  | t + 2, _, A, i =>
      (∑ j, A i j * debiasedPowerIter (t + 1) A j) - debiasedPowerIter t A i

theorem debiasedPowerIter_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    debiasedPowerIter 0 A i = 1 := rfl

theorem debiasedPowerIter_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    debiasedPowerIter 1 A i = ∑ j, A i j := rfl

theorem debiasedPowerIter_add_two (t : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    debiasedPowerIter (t + 2) A i =
      (∑ j, A i j * debiasedPowerIter (t + 1) A j) - debiasedPowerIter t A i := rfl

/-- Non-backtracking walk messages (`poly-iterations.tex`, Section `sec:combi-obstructions`):
$m_{0, u \to v} = 1$, $m_{t+1, u \to v} = \sum_{w \neq u} A_{vw} m_{t, v \to w}$. -/
@[expose] def nbMsg :
    ∀ (_ : ℕ) {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ
  | 0, _, _, _, _ => 1
  | t + 1, _, A, u, v => ∑ w ∈ Finset.univ.erase u, A v w * nbMsg t A v w

theorem nbMsg_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n) :
    nbMsg 0 A u v = 1 := rfl

theorem nbMsg_succ (t : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n) :
    nbMsg (t + 1) A u v = ∑ w ∈ Finset.univ.erase u, A v w * nbMsg t A v w := rfl

/-- Non-backtracking walk power iteration (`poly-iterations.tex`, Section `sec:combi-obstructions`):
$y_0 = \mathbf{1}$ and $y_{t+1, i} = \sum_k A_{ik} m_{t, i \to k}$. -/
@[expose] def nbWalkIter :
    ∀ (_ : ℕ) {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ
  | 0, _, _, _ => 1
  | t + 1, _, A, i => ∑ k, A i k * nbMsg t A i k

theorem nbWalkIter_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    nbWalkIter 0 A i = 1 := rfl

theorem nbWalkIter_succ (t : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    nbWalkIter (t + 1) A i = ∑ k, A i k * nbMsg t A i k := rfl

/-- The $t$-path diagram evaluation $Z_{t\text{-path}, i}(A)$: sum over injective walks of length
$t$ starting at $i$. -/
@[expose] def pathDiagramEval (t : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ φ ∈ Finset.univ.filter (fun φ : Fin (t + 1) ↪ Fin n ↦ φ 0 = i),
    ∏ r : Fin t, A (φ r.castSucc) (φ r.succ)

theorem pathDiagramEval_eq (t : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    pathDiagramEval t A i =
      ∑ φ ∈ Finset.univ.filter (fun φ : Fin (t + 1) ↪ Fin n ↦ φ 0 = i),
        ∏ r : Fin t, A (φ r.castSucc) (φ r.succ) := rfl

/-- Non-backtracking predicate for a walk of length $t$: $w(r + 2) \neq w(r)$ for all
$r + 2 \le t$. -/
@[expose] def IsNBWalk {α : Type*} {t : ℕ} (w : Fin (t + 1) → α) : Prop :=
  ∀ r : ℕ, (hr : r + 2 ≤ t) → w ⟨r + 2, by omega⟩ ≠ w ⟨r, by omega⟩

/-- Loop-free predicate for a walk of length $t$: $w(r) \neq w(r + 1)$ for all $r < t$. -/
@[expose] def IsLoopFreeWalk {α : Type*} {t : ℕ} (w : Fin (t + 1) → α) : Prop :=
  ∀ r : Fin t, w r.castSucc ≠ w r.succ

theorem isLoopFreeWalk_eq {α : Type*} {t : ℕ} (w : Fin (t + 1) → α) :
    IsLoopFreeWalk w = ∀ r : Fin t, w r.castSucc ≠ w r.succ := rfl

instance {α : Type*} [DecidableEq α] {t : ℕ} (w : Fin (t + 1) → α) : Decidable (IsNBWalk w) := by
  unfold IsNBWalk
  exact decidable_of_iff (∀ r : Fin (t - 1), w ⟨r.1 + 2, by omega⟩ ≠ w ⟨r.1, by omega⟩)
    ⟨fun h r hr ↦ h ⟨r, by omega⟩, fun h r ↦ h r.1 (by omega)⟩

instance {α : Type*} [DecidableEq α] {t : ℕ} (w : Fin (t + 1) → α) :
    Decidable (IsLoopFreeWalk w) := by
  unfold IsLoopFreeWalk; infer_instance

/-- Walk-sum expansion of `nbMsg`: `nbMsg t A u v` sums the edge-weight products of all
non-backtracking walks of length $t$ starting at $v$ whose first step avoids $u$. -/
theorem nbMsg_eq_sum_walks {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (t : ℕ) (u v : Fin n),
      nbMsg t A u v =
        ∑ w : Fin (t + 1) → Fin n,
          if w 0 = v ∧ IsNBWalk w ∧ (∀ h : 0 < t, w ⟨1, by omega⟩ ≠ u) then
            ∏ r : Fin t, A (w r.castSucc) (w r.succ)
          else 0 := by
  intro t
  induction t with
  | zero =>
    intro u v
    rw [nbMsg, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun w : Fin 1 → Fin n ↦
        w 0 = v ∧ IsNBWalk w ∧ (∀ h : 0 < 0, w ⟨1, by omega⟩ ≠ u)) = {fun _ ↦ v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun x ↦ by rw [Fin.eq_zero x, h.1],
        fun h ↦ ⟨congrFun h 0, fun _ hr ↦ by omega, fun h0 ↦ by omega⟩⟩
    rw [hfilt]; simp
  | succ t ih =>
    intro u v
    rw [nbMsg]
    simp_rw [ih, Finset.mul_sum]
    have hsplit : ∀ w : Fin (t + 2) → Fin n,
        (if w 0 = v ∧ IsNBWalk w ∧ (∀ _ : 0 < t + 1, w ⟨1, by omega⟩ ≠ u) then
          ∏ r : Fin (t + 1), A (w r.castSucc) (w r.succ)
        else 0) =
        ∑ x ∈ Finset.univ.erase u,
          if w 0 = v ∧ w ⟨1, by omega⟩ = x ∧
              IsNBWalk (fun s : Fin (t + 1) ↦ w s.succ) ∧
              (∀ h : 0 < t, (fun s : Fin (t + 1) ↦ w s.succ) ⟨1, by omega⟩ ≠ v) then
            A v x * ∏ r : Fin t, A (w r.succ.castSucc) (w r.succ.succ)
          else 0 := by
      intro w
      by_cases h1 : w 0 = v ∧ IsNBWalk w ∧ w ⟨1, by omega⟩ ≠ u
      · obtain ⟨hw0, hnb, hw1⟩ := h1
        rw [ite_eq_left ⟨hw0, hnb, fun _ ↦ hw1⟩]
        have hmem : w ⟨1, by omega⟩ ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨hw1, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single (w ⟨1, by omega⟩)]
        · have hnb' : IsNBWalk (fun s : Fin (t + 1) ↦ w s.succ) := fun r hr ↦
            hnb (r + 1) (by omega)
          have hno : ∀ h : 0 < t, (fun s : Fin (t + 1) ↦ w s.succ) ⟨1, by omega⟩ ≠ v := fun h ↦ by
            rw [← hw0]; exact hnb 0 (by omega)
          rw [ite_eq_left ⟨hw0, rfl, hnb', hno⟩, Fin.prod_univ_succ]
          congr 1
          have h0 : w (Fin.castSucc 0) = v := hw0
          rw [h0]; rfl
        · intro x _ hne; rw [ite_eq_right (fun h ↦ hne h.2.1.symm)]
        · intro h; exact absurd hmem h
      · rw [ite_eq_right (fun h ↦ h1 ⟨h.1, h.2.1, h.2.2 (by omega)⟩)]
        symm
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
        rw [ite_eq_right]
        rintro ⟨hw0, hw1, hnb', hno⟩
        apply h1
        refine ⟨hw0, fun r hr ↦ ?_, hw1 ▸ hxu⟩
        cases r with
        | zero => simpa [hw0] using hno (by omega)
        | succ r' => exact hnb' r' (by omega)
    rw [Finset.sum_congr rfl fun w _ ↦ hsplit w]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    let f : (Fin (t + 1) → Fin n) → (Fin (t + 2) → Fin n) := fun w' ↦ Fin.cons v w'
    have h_inj : Function.Injective f := fun a b h ↦ by
      funext s; have := congrFun h s.succ; simpa [f] using this
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun w' _ ↦ f w') ?_ (fun _ _ _ _ h ↦ h_inj h) ?_ ?_
    · intro w' hw'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
      have htail : (fun s : Fin (t + 1) ↦ f w' s.succ) = w' := funext fun s ↦ by simp [f]
      refine ⟨by simp [f], by simpa [f] using hw'.1, ?_, ?_⟩
      · rw [htail]; exact hw'.2.1
      · intro h
        change f w' (Fin.succ ⟨1, by omega⟩) ≠ v
        rw [show f w' (Fin.succ ⟨1, by omega⟩) = w' ⟨1, by omega⟩ from Fin.cons_succ _ _ _]
        exact hw'.2.2 h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨fun s ↦ w s.succ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hw.2.1, hw.2.2.1, hw.2.2.2⟩
      · funext s
        refine Fin.cases (by simp [f, hw.1]) (fun _ ↦ by simp [f]) s
    · intro w' _
      simp [f]

/-- Walk-sum expansion of `nbWalkIter` when $A$ has zero diagonal. -/
theorem nbWalkIter_eq_sum_walks {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ u : Fin n, A u u = 0) (t : ℕ) (i : Fin n) :
    nbWalkIter t A i =
      ∑ w : Fin (t + 1) → Fin n,
        if w 0 = i ∧ IsNBWalk w ∧ IsLoopFreeWalk w then
          ∏ r : Fin t, A (w r.castSucc) (w r.succ)
        else 0 := by
  cases t with
  | zero =>
    rw [nbWalkIter, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun w : Fin 1 → Fin n ↦
        w 0 = i ∧ IsNBWalk w ∧ IsLoopFreeWalk w) = {fun _ ↦ i} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun x ↦ by rw [Fin.eq_zero x, h.1],
        fun h ↦ ⟨congrFun h 0, fun _ hr ↦ by omega, fun r ↦ Fin.elim0 r⟩⟩
    rw [hfilt]; simp
  | succ t =>
    rw [nbWalkIter]
    simp_rw [nbMsg_eq_sum_walks A t, Finset.mul_sum]
    have hdrop : ∀ w : Fin (t + 2) → Fin n,
        (if w 0 = i ∧ IsNBWalk w ∧ IsLoopFreeWalk w then
          ∏ r : Fin (t + 1), A (w r.castSucc) (w r.succ)
        else 0) =
        if w 0 = i ∧ IsNBWalk w then
          ∏ r : Fin (t + 1), A (w r.castSucc) (w r.succ)
        else 0 := by
      intro w
      by_cases h1 : w 0 = i ∧ IsNBWalk w
      · by_cases hlf : IsLoopFreeWalk w
        · rw [ite_eq_left ⟨h1.1, h1.2, hlf⟩, ite_eq_left h1]
        · rw [ite_eq_right (fun h ↦ hlf h.2.2), ite_eq_left h1]
          unfold IsLoopFreeWalk at hlf
          push Not at hlf
          obtain ⟨r, hr⟩ := hlf
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hr, hdiag])
      · rw [ite_eq_right (fun h ↦ h1 ⟨h.1, h.2.1⟩), ite_eq_right h1]
    rw [Finset.sum_congr rfl fun w _ ↦ hdrop w]
    have hsplit : ∀ w : Fin (t + 2) → Fin n,
        (if w 0 = i ∧ IsNBWalk w then
          ∏ r : Fin (t + 1), A (w r.castSucc) (w r.succ)
        else 0) =
        ∑ k : Fin n,
          if w 0 = i ∧ w ⟨1, by omega⟩ = k ∧
              IsNBWalk (fun s : Fin (t + 1) ↦ w s.succ) ∧
              (∀ h : 0 < t, (fun s : Fin (t + 1) ↦ w s.succ) ⟨1, by omega⟩ ≠ i) then
            A i k * ∏ r : Fin t, A (w r.succ.castSucc) (w r.succ.succ)
          else 0 := by
      intro w
      by_cases h1 : w 0 = i ∧ IsNBWalk w
      · obtain ⟨hw0, hnb⟩ := h1
        rw [ite_eq_left ⟨hw0, hnb⟩]
        rw [Finset.sum_eq_single (w ⟨1, by omega⟩)]
        · have hnb' : IsNBWalk (fun s : Fin (t + 1) ↦ w s.succ) := fun r hr ↦
            hnb (r + 1) (by omega)
          have hno : ∀ h : 0 < t, (fun s : Fin (t + 1) ↦ w s.succ) ⟨1, by omega⟩ ≠ i := fun h ↦ by
            rw [← hw0]; exact hnb 0 (by omega)
          rw [ite_eq_left ⟨hw0, rfl, hnb', hno⟩, Fin.prod_univ_succ]
          congr 1
          have h0 : w (Fin.castSucc 0) = i := hw0
          rw [h0]; rfl
        · intro k _ hne; rw [ite_eq_right (fun h ↦ hne h.2.1.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right h1]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [ite_eq_right]
        rintro ⟨hw0, _, hnb', hno⟩
        apply h1
        refine ⟨hw0, fun r hr ↦ ?_⟩
        cases r with
        | zero => simpa [hw0] using hno (by omega)
        | succ r' => exact hnb' r' (by omega)
    rw [Finset.sum_congr rfl fun w _ ↦ hsplit w]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let f : (Fin (t + 1) → Fin n) → (Fin (t + 2) → Fin n) := fun w' ↦ Fin.cons i w'
    have h_inj : Function.Injective f := fun a b h ↦ by
      funext s; have := congrFun h s.succ; simpa [f] using this
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun w' _ ↦ f w') ?_ (fun _ _ _ _ h ↦ h_inj h) ?_ ?_
    · intro w' hw'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
      have htail : (fun s : Fin (t + 1) ↦ f w' s.succ) = w' := funext fun s ↦ by simp [f]
      refine ⟨by simp [f], by simpa [f] using hw'.1, ?_, ?_⟩
      · rw [htail]; exact hw'.2.1
      · intro h
        change f w' (Fin.succ ⟨1, by omega⟩) ≠ i
        rw [show f w' (Fin.succ ⟨1, by omega⟩) = w' ⟨1, by omega⟩ from Fin.cons_succ _ _ _]
        exact hw'.2.2 h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨fun s ↦ w s.succ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hw.2.1, hw.2.2.1, hw.2.2.2⟩
      · funext s
        refine Fin.cases (by simp [f, hw.1]) (fun _ ↦ by simp [f]) s
    · intro w' _
      simp [f]

/-- Exact decomposition of `nbWalkIter t A i - pathDiagramEval t A i` as the sum over
non-backtracking, loop-free, non-injective walks of length $t$ from $i$. -/
theorem nbWalkIter_sub_pathDiagramEval_eq_sum_walks {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ u : Fin n, A u u = 0) (t : ℕ) (i : Fin n) :
    nbWalkIter t A i - pathDiagramEval t A i =
      ∑ w : Fin (t + 1) → Fin n,
        if w 0 = i ∧ IsNBWalk w ∧ IsLoopFreeWalk w ∧ ¬ Function.Injective w then
          ∏ r : Fin t, A (w r.castSucc) (w r.succ)
        else 0 := by
  rw [nbWalkIter_eq_sum_walks A hdiag t i]
  have hpath : pathDiagramEval t A i =
      ∑ w : Fin (t + 1) → Fin n,
        if w 0 = i ∧ IsNBWalk w ∧ IsLoopFreeWalk w ∧ Function.Injective w then
          ∏ r : Fin t, A (w r.castSucc) (w r.succ)
        else 0 := by
    rw [pathDiagramEval, ← Finset.sum_filter]
    refine Finset.sum_bij (fun φ _ ↦ (φ : Fin (t + 1) → Fin n)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro φ hφ
      have h0 : φ 0 = i := (Finset.mem_filter.mp hφ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, ?_, ?_, φ.injective⟩
      · intro r hr heq; have := φ.injective heq; simp [Fin.ext_iff] at this
      · intro r heq; have := φ.injective heq; simp [Fin.ext_iff] at this
    · intro φ₁ _ φ₂ _ h; exact Function.Embedding.ext fun x ↦ congrFun h x
    · intro w hw
      obtain ⟨hw0, _, _, hinj⟩ := (Finset.mem_filter.mp hw).2
      exact ⟨⟨w, hinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩, rfl⟩
  rw [hpath, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h1 : w 0 = i ∧ IsNBWalk w ∧ IsLoopFreeWalk w
  · by_cases hinj : Function.Injective w
    · simp [h1.1, h1.2.1, h1.2.2, hinj]
    · simp [h1.1, h1.2.1, h1.2.2, hinj]
  · have ha : ¬(w 0 = i ∧ IsNBWalk w ∧ IsLoopFreeWalk w ∧ Function.Injective w) :=
      fun h ↦ h1 ⟨h.1, h.2.1, h.2.2.1⟩
    have hb : ¬(w 0 = i ∧ IsNBWalk w ∧ IsLoopFreeWalk w ∧ ¬Function.Injective w) :=
      fun h ↦ h1 ⟨h.1, h.2.1, h.2.2.1⟩
    simp [h1, ha, hb]

/-! ### Section 2: Canonical $(q, t)$-Traversals (`def:traversal`) -/

/-- Deduplicate a list preserving the **first** occurrence of each element. -/
@[expose] def firstVisitList {α : Type*} [DecidableEq α] (l : List α) : List α :=
  l.reverse.dedup.reverse

private theorem list_dedup_append_singleton {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    (l ++ [a]).dedup = (l.filter (· != a)).dedup ++ [a] := by
  induction l with
  | nil => simp
  | cons b tl ih =>
    simp only [List.cons_append, List.filter_cons]
    by_cases hba : b = a
    · subst hba
      have hmem : b ∈ tl ++ [b] := by simp
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [List.dedup_cons_of_mem hmem, ih]
    · have hne : (b != a) = true := bne_iff_ne.mpr hba
      simp only [hne, ↓reduceIte]
      by_cases hbt : b ∈ tl
      · have hm1 : b ∈ tl ++ [a] := List.mem_append_left _ hbt
        have hm2 : b ∈ tl.filter (· != a) := List.mem_filter.mpr ⟨hbt, hne⟩
        rw [List.dedup_cons_of_mem hm1, List.dedup_cons_of_mem hm2, ih]
      · have hm1 : b ∉ tl ++ [a] := by simp [hbt, hba]
        have hm2 : b ∉ tl.filter (· != a) := fun h ↦ hbt (List.mem_filter.mp h).1
        rw [List.dedup_cons_of_notMem hm1, List.dedup_cons_of_notMem hm2, ih, List.cons_append]

private theorem firstVisitList_cons {α : Type*} [DecidableEq α] (a : α) (tl : List α) :
    firstVisitList (a :: tl) = a :: firstVisitList (tl.filter (· != a)) := by
  dsimp only [firstVisitList]
  rw [List.reverse_cons, list_dedup_append_singleton, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.filter_reverse]

theorem firstVisitList_nodup {α : Type*} [DecidableEq α] (l : List α) :
    (firstVisitList l).Nodup :=
  List.nodup_reverse.mpr (List.nodup_dedup _)

theorem mem_firstVisitList {α : Type*} [DecidableEq α] {l : List α} {x : α} :
    x ∈ firstVisitList l ↔ x ∈ l := by
  simp [firstVisitList]

private theorem list_dedup_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) :
    (l.map f).dedup = l.dedup.map f := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons]
    by_cases h : a ∈ tl
    · have hf_mem : f a ∈ tl.map f := List.mem_map_of_mem h
      rw [List.dedup_cons_of_mem hf_mem, List.dedup_cons_of_mem h, ih]
    · have hf_not : f a ∉ tl.map f := fun hm ↦ by
        obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hm; exact h (hf hfx ▸ hx)
      rw [List.dedup_cons_of_notMem hf_not, List.dedup_cons_of_notMem h, List.map_cons, ih]

theorem firstVisitList_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) :
    firstVisitList (l.map f) = (firstVisitList l).map f := by
  dsimp only [firstVisitList]
  rw [← List.map_reverse, list_dedup_map_of_injective hf, List.map_reverse]

/-- Lexicographical flattening of `(r, s) : Fin q × Fin (t + 1)` to `Fin (q * (t + 1))`. -/
@[expose] def travLexEquiv (q t : ℕ) : Fin q × Fin (t + 1) ≃ Fin (q * (t + 1)) where
  toFun p := ⟨p.1.1 * (t + 1) + p.2.1, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    calc p.1.1 * (t + 1) + p.2.1
        < p.1.1 * (t + 1) + (t + 1) := Nat.add_lt_add_left h2 _
      _ = (p.1.1 + 1) * (t + 1) := by ring
      _ ≤ q * (t + 1) := Nat.mul_le_mul_right (t + 1) h1⟩
  invFun k :=
    (⟨k.1 / (t + 1), Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩,
     ⟨k.1 % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [mul_comm, Nat.mul_add_div (Nat.succ_pos t), Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp only
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    ext
    dsimp only
    have h := Nat.div_add_mod k.1 (t + 1)
    rw [mul_comm] at h
    exact h

/-- Flattened list of all vertices visited by a $q$-tuple of walks of length $t$, in
lexicographical order. -/
@[expose] def walkVertexList {α : Type*} {q t : ℕ} (w : Fin q → Fin (t + 1) → α) : List α :=
  List.ofFn fun k : Fin (q * (t + 1)) ↦
    let p := (travLexEquiv q t).symm k
    w p.1 p.2

theorem walkVertexList_eq {α : Type*} {q t : ℕ} (w : Fin q → Fin (t + 1) → α) :
    walkVertexList w = List.ofFn fun k : Fin (q * (t + 1)) ↦
      let p := (travLexEquiv q t).symm k
      w p.1 p.2 := rfl

/-- A **canonical $(q, t)$-traversal** (`def:traversal`): a $q$-tuple of length-$t$ walks on
vertex set `Fin (numNonRoot + 1)` all starting at root `0`, labeled in first-visit lexicographical
order (`firstVisitList (walkVertexList walk) = List.finRange (numNonRoot + 1)`). -/
structure CanonicalTraversal (q t : ℕ) where
  /-- Number of non-root vertices (at most `q * t`). -/
  numNonRoot : Fin (q * t + 1)
  /-- The `q` walks of length `t` on `Fin (numNonRoot.1 + 1)`. -/
  walk : Fin q → Fin (t + 1) → Fin (numNonRoot.1 + 1)
  starts_root : ∀ r : Fin q, walk r 0 = 0
  canonical : firstVisitList (walkVertexList walk) = List.finRange (numNonRoot.1 + 1)

/-- Number of vertices $V(\gamma)$ of a canonical traversal. -/
abbrev CanonicalTraversal.V {q t : ℕ} (γ : CanonicalTraversal q t) : ℕ :=
  γ.numNonRoot.1 + 1

theorem CanonicalTraversal.V_eq {q t : ℕ} (γ : CanonicalTraversal q t) :
    γ.V = γ.numNonRoot.1 + 1 := rfl

instance {q t : ℕ} : DecidableEq (CanonicalTraversal q t) := fun a b ↦ by
  cases a with | mk n1 w1 h1 c1 =>
  cases b with | mk n2 w2 h2 c2 =>
  by_cases hn : n1 = n2
  · subst hn
    by_cases hw : w1 = w2
    · subst hw; exact isTrue rfl
    · exact isFalse (fun h ↦ hw (by cases h; rfl))
  · exact isFalse (fun h ↦ hn (by cases h; rfl))

instance {q t : ℕ} : Fintype (CanonicalTraversal q t) := by
  let S := Σ n : Fin (q * t + 1),
    { w : Fin q → Fin (t + 1) → Fin (n.1 + 1) //
      (∀ r : Fin q, w r 0 = 0) ∧ firstVisitList (walkVertexList w) = List.finRange (n.1 + 1) }
  exact Fintype.ofEquiv S
    { toFun := fun ⟨n, w, h1, h2⟩ ↦ ⟨n, w, h1, h2⟩
      invFun := fun γ ↦ ⟨γ.numNonRoot, γ.walk, γ.starts_root, γ.canonical⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

/-- Edge multiset $E(\gamma)$ of a canonical traversal $\gamma$. -/
@[expose] def CanonicalTraversal.edgeMultiset {q t : ℕ} (γ : CanonicalTraversal q t) :
    Multiset (Sym2 (Fin γ.V)) :=
  (Finset.univ : Finset (Fin q × Fin t)).val.map fun p ↦
    s(γ.walk p.1 p.2.castSucc, γ.walk p.1 p.2.succ)

theorem CanonicalTraversal.edgeMultiset_eq {q t : ℕ} (γ : CanonicalTraversal q t) :
    γ.edgeMultiset = (Finset.univ : Finset (Fin q × Fin t)).val.map fun p ↦
      s(γ.walk p.1 p.2.castSucc, γ.walk p.1 p.2.succ) := rfl

/-- Evenness of a traversal: every undirected edge appears an even number of times. -/
@[expose] def CanonicalTraversal.IsEven {q t : ℕ} (γ : CanonicalTraversal q t) : Prop :=
  ∀ e : Sym2 (Fin γ.V), Even (γ.edgeMultiset.count e)

theorem CanonicalTraversal.isEven_eq {q t : ℕ} (γ : CanonicalTraversal q t) :
    γ.IsEven = ∀ e : Sym2 (Fin γ.V), Even (γ.edgeMultiset.count e) := rfl

/-- Non-backtracking property of a traversal. -/
@[expose] def CanonicalTraversal.IsNonBacktracking {q t : ℕ} (γ : CanonicalTraversal q t) : Prop :=
  ∀ r : Fin q, IsNBWalk (γ.walk r)

/-- Loop-free property of a traversal. -/
@[expose] def CanonicalTraversal.IsLoopFree {q t : ℕ} (γ : CanonicalTraversal q t) : Prop :=
  ∀ r : Fin q, IsLoopFreeWalk (γ.walk r)

theorem CanonicalTraversal.isLoopFree_eq {q t : ℕ} (γ : CanonicalTraversal q t) :
    γ.IsLoopFree = ∀ r : Fin q, IsLoopFreeWalk (γ.walk r) := rfl

/-- Non-full-forward property: every walk of the traversal revisits at least one vertex. -/
@[expose] def CanonicalTraversal.IsNonFullForward {q t : ℕ} (γ : CanonicalTraversal q t) : Prop :=
  ∀ r : Fin q, ¬ Function.Injective (γ.walk r)

instance {q t : ℕ} (γ : CanonicalTraversal q t) : Decidable γ.IsEven := by
  unfold CanonicalTraversal.IsEven; infer_instance

instance {q t : ℕ} (γ : CanonicalTraversal q t) : Decidable γ.IsNonBacktracking := by
  unfold CanonicalTraversal.IsNonBacktracking; infer_instance

instance {q t : ℕ} (γ : CanonicalTraversal q t) : Decidable γ.IsLoopFree := by
  unfold CanonicalTraversal.IsLoopFree; infer_instance

instance {q t : ℕ} (γ : CanonicalTraversal q t) : Decidable γ.IsNonFullForward := by
  unfold CanonicalTraversal.IsNonFullForward; infer_instance

/-- $\overline{\mathcal{W}}_t^q$: even, non-backtracking, loop-free canonical
$(q, t)$-traversals. -/
@[expose] def calWBar (q t : ℕ) : Finset (CanonicalTraversal q t) :=
  Finset.univ.filter fun γ ↦ γ.IsEven ∧ γ.IsNonBacktracking ∧ γ.IsLoopFree

/-- $\mathcal{W}_t^q$: even, non-backtracking, loop-free, non-full-forward canonical
$(q, t)$-traversals (`def:traversal`). -/
@[expose] def calW (q t : ℕ) : Finset (CanonicalTraversal q t) :=
  Finset.univ.filter fun γ ↦ γ.IsEven ∧ γ.IsNonBacktracking ∧ γ.IsLoopFree ∧ γ.IsNonFullForward

/-- Diagram evaluation $Z_{\gamma, i}(A)$ of a canonical traversal $\gamma$ at root $i$. -/
@[expose] def CanonicalTraversal.eval {q t n : ℕ} (γ : CanonicalTraversal q t)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ φ ∈ Finset.univ.filter (fun φ : Fin γ.V ↪ Fin n ↦ φ 0 = i),
    ∏ r : Fin q, ∏ s : Fin t, A (φ (γ.walk r s.castSucc)) (φ (γ.walk r s.succ))

theorem CanonicalTraversal.eval_eq {q t n : ℕ} (γ : CanonicalTraversal q t)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    γ.eval A i =
      ∑ φ ∈ Finset.univ.filter (fun φ : Fin γ.V ↪ Fin n ↦ φ 0 = i),
        ∏ r : Fin q, ∏ s : Fin t, A (φ (γ.walk r s.castSucc)) (φ (γ.walk r s.succ)) := rfl

private theorem firstVisitList_walkVertexList_length {α : Type*} [DecidableEq α]
    {q t : ℕ} (hq : 1 ≤ q) (i : α) (w : Fin q → Fin (t + 1) → α)
    (hw0 : ∀ r : Fin q, w r 0 = i) :
    1 ≤ (firstVisitList (walkVertexList w)).length ∧
    (firstVisitList (walkVertexList w)).length ≤ q * t + 1 := by
  let L := walkVertexList w
  have hi_mem : i ∈ L := by
    dsimp only [L, walkVertexList]
    rw [List.mem_ofFn]
    refine ⟨travLexEquiv q t (⟨0, hq⟩, 0), ?_⟩
    rw [(travLexEquiv q t).symm_apply_apply]
    exact hw0 ⟨0, hq⟩
  have hpos : 1 ≤ (firstVisitList L).length :=
    List.length_pos_of_mem (mem_firstVisitList.mpr hi_mem)
  have hle : (firstVisitList L).length ≤ q * t + 1 := by
    have hcard : (firstVisitList L).toFinset.card = (firstVisitList L).length :=
      List.toFinset_card_of_nodup (firstVisitList_nodup L)
    rw [← hcard]
    let S : Finset α := insert i
      ((Finset.univ : Finset (Fin q × Fin t)).image fun p ↦ w p.1 p.2.succ)
    have hsub : (firstVisitList L).toFinset ⊆ S := by
      intro x hx
      have hxm : x ∈ L := mem_firstVisitList.mp (List.mem_toFinset.mp hx)
      dsimp only [L, walkVertexList] at hxm
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hxm
      let p := (travLexEquiv q t).symm k
      refine Fin.cases ?_ (fun s' ↦ ?_) p.2
      · rw [hw0 p.1]; exact Finset.mem_insert_self i _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(p.1, s'), Finset.mem_univ _, rfl⟩)
    calc (firstVisitList L).toFinset.card ≤ S.card := Finset.card_le_card hsub
      _ ≤ 1 + ((Finset.univ : Finset (Fin q × Fin t)).image fun p ↦ w p.1 p.2.succ).card := by
          dsimp only [S]
          have := Finset.card_insert_le i
            ((Finset.univ : Finset (Fin q × Fin t)).image fun p ↦ w p.1 p.2.succ)
          omega
      _ ≤ 1 + (Finset.univ : Finset (Fin q × Fin t)).card :=
          Nat.add_le_add_left Finset.card_image_le 1
      _ = q * t + 1 := by simp [Nat.add_comm]
  exact ⟨hpos, hle⟩

private theorem firstVisitList_walkVertexList_head {α : Type*} [DecidableEq α]
    {q t : ℕ} (hq : 1 ≤ q) (i : α) (w : Fin q → Fin (t + 1) → α)
    (hw0 : ∀ r : Fin q, w r 0 = i) :
    ∀ h : 0 < (firstVisitList (walkVertexList w)).length,
      (firstVisitList (walkVertexList w)).get ⟨0, h⟩ = i := by
  intro h
  have hpos : 0 < q * (t + 1) := by positivity
  have hne : walkVertexList w ≠ [] := by
    intro heq
    have := congrArg List.length heq
    simp [walkVertexList] at this
    omega
  obtain ⟨a, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
  have ha : a = i := by
    have h0 : (walkVertexList w).get ⟨0, by rw [hcons]; simp⟩ = a := by simp [hcons]
    have h1 : (walkVertexList w).get
        ⟨0, by simp only [walkVertexList, List.length_ofFn]; exact hpos⟩ = i := by
      simp only [walkVertexList, List.get_eq_getElem, List.getElem_ofFn]
      have hsymm : (travLexEquiv q t).symm ⟨0, hpos⟩ = (⟨0, hq⟩, 0) := by
        ext <;> simp [travLexEquiv]
      rw [hsymm]
      exact hw0 ⟨0, hq⟩
    exact h0.symm.trans h1
  subst ha
  have hfv : firstVisitList (walkVertexList w) = a :: firstVisitList (tl.filter (· != a)) := by
    rw [hcons, firstVisitList_cons]
  simp [hfv]

private def walkTupleToFun {q t n : ℕ} (hq : 1 ≤ q) (i : Fin n)
    (x : { w : Fin q → Fin (t + 1) → Fin n // ∀ r : Fin q, w r 0 = i }) :
    Σ γ : CanonicalTraversal q t, { φ : Fin γ.V ↪ Fin n // φ 0 = i } :=
  let w := x.1
  let hw0 := x.2
  let D := firstVisitList (walkVertexList w)
  have hlen := firstVisitList_walkVertexList_length hq i w hw0
  have hD_nodup : D.Nodup := firstVisitList_nodup _
  have hV_eq : D.length - 1 + 1 = D.length := Nat.sub_add_cancel hlen.1
  let φFun : Fin (D.length - 1 + 1) → Fin n := fun k ↦ D.get (Fin.cast hV_eq k)
  have hφ_inj : Function.Injective φFun := fun a b hab ↦ by
    have hcast := (List.nodup_iff_injective_get.mp hD_nodup) hab
    exact Fin.ext (by simpa [Fin.ext_iff] using hcast)
  let φ : Fin (D.length - 1 + 1) ↪ Fin n := ⟨φFun, hφ_inj⟩
  have hφ0 : φ 0 = i := firstVisitList_walkVertexList_head hq i w hw0 (by omega)
  have hmem_D : ∀ r s, w r s ∈ D := fun r s ↦ by
    rw [mem_firstVisitList]
    dsimp only [walkVertexList]
    rw [List.mem_ofFn]
    exact ⟨travLexEquiv q t (r, s), by rw [(travLexEquiv q t).symm_apply_apply]⟩
  let u : Fin q → Fin (t + 1) → Fin (D.length - 1 + 1) := fun r s ↦
    ⟨D.idxOf (w r s), by
      have := List.idxOf_lt_length_of_mem (hmem_D r s); omega⟩
  have hφu : ∀ r s, φ (u r s) = w r s := fun r s ↦ by
    change D.get ⟨D.idxOf (w r s), _⟩ = w r s
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem_D r s))
  have hu0 : ∀ r, u r 0 = 0 := fun r ↦
    hφ_inj ((hφu r 0).trans ((hw0 r).trans hφ0.symm))
  have hcanon : firstVisitList (walkVertexList u) = List.finRange (D.length - 1 + 1) := by
    have hmap : (walkVertexList u).map φ = walkVertexList w := by
      dsimp only [walkVertexList]
      rw [List.map_ofFn]
      congr 1; funext k; exact hφu _ _
    have hfv_map : (firstVisitList (walkVertexList u)).map φ = D := by
      rw [← firstVisitList_map_of_injective φ.injective, hmap]
    have hfin_map : (List.finRange (D.length - 1 + 1)).map φ = D := by
      refine List.ext_get (by simp [hV_eq]) fun k hk1 hk2 ↦ ?_
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
      rfl
    exact List.map_injective_iff.mpr φ.injective (hfv_map.trans hfin_map.symm)
  have hD_le : D.length ≤ q * t + 1 := hlen.2
  ⟨⟨⟨D.length - 1, by omega⟩, u, hu0, hcanon⟩, ⟨φ, hφ0⟩⟩

private theorem walkTupleToFun_left_inv {q t n : ℕ} (hq : 1 ≤ q) (i : Fin n) :
    Function.LeftInverse
      (fun ⟨γ, φ, hφ0⟩ ↦
        (⟨fun r s ↦ φ (γ.walk r s), fun r ↦ by dsimp only; rw [γ.starts_root r, hφ0]⟩ :
          { w : Fin q → Fin (t + 1) → Fin n // ∀ r : Fin q, w r 0 = i }))
      (walkTupleToFun hq i) := by
  rintro ⟨w, hw0⟩
  ext r s
  dsimp only [walkTupleToFun]
  have hmem : w r s ∈ firstVisitList (walkVertexList w) := by
    rw [mem_firstVisitList]
    dsimp only [walkVertexList]
    rw [List.mem_ofFn]
    exact ⟨travLexEquiv q t (r, s), by rw [(travLexEquiv q t).symm_apply_apply]⟩
  exact congrArg Fin.val (List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem))

private theorem walkTupleToFun_right_inv {q t n : ℕ} (hq : 1 ≤ q) (i : Fin n) :
    Function.RightInverse
      (fun ⟨γ, φ, hφ0⟩ ↦
        (⟨fun r s ↦ φ (γ.walk r s), fun r ↦ by dsimp only; rw [γ.starts_root r, hφ0]⟩ :
          { w : Fin q → Fin (t + 1) → Fin n // ∀ r : Fin q, w r 0 = i }))
      (walkTupleToFun hq i) := by
  rintro ⟨⟨m, u, hu0, hcanon⟩, φ, hφ0⟩
  dsimp only [walkTupleToFun]
  let w : Fin q → Fin (t + 1) → Fin n := fun r s ↦ φ (u r s)
  have hw_map : walkVertexList w = (walkVertexList u).map φ := by
    dsimp only [walkVertexList, w]
    rw [List.map_ofFn]; rfl
  have hD_eq : firstVisitList (walkVertexList w) = (List.finRange (m.1 + 1)).map φ := by
    rw [hw_map, firstVisitList_map_of_injective φ.injective, hcanon]
  have hD_len : (firstVisitList (walkVertexList w)).length = m.1 + 1 := by
    rw [hD_eq, List.length_map, List.length_finRange]
  have hget : ∀ (k : ℕ) (hk : k < m.1 + 1),
      (firstVisitList (walkVertexList w)).get ⟨k, by omega⟩ = φ ⟨k, hk⟩ := fun k hk ↦ by
    have h1 : (firstVisitList (walkVertexList w))[k]'(by omega) =
        ((List.finRange (m.1 + 1)).map φ)[k]'(by simp [hk]) := by
      simp only [hD_eq]
    simpa [List.get_eq_getElem] using h1
  have hu_eq : ∀ r s, (firstVisitList (walkVertexList w)).idxOf (φ (u r s)) = (u r s).1 := by
    intro r s
    have hm : φ (u r s) ∈ firstVisitList (walkVertexList w) := by
      rw [hD_eq, List.mem_map]
      exact ⟨u r s, List.mem_finRange _, rfl⟩
    have hidx_lt : (firstVisitList (walkVertexList w)).idxOf (φ (u r s)) < m.1 + 1 := by
      have := List.idxOf_lt_length_of_mem hm; omega
    have h1 := hget ((firstVisitList (walkVertexList w)).idxOf (φ (u r s))) hidx_lt
    have h2 : (firstVisitList (walkVertexList w)).get
        ⟨(firstVisitList (walkVertexList w)).idxOf (φ (u r s)), by omega⟩ = φ (u r s) :=
      List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
    exact congrArg Fin.val (φ.injective (h1.symm.trans h2))
  refine Sigma.ext ?_ ?_
  · have hct : ∀ {a b : CanonicalTraversal q t},
        a.numNonRoot.1 = b.numNonRoot.1 →
        (∀ r s, (a.walk r s).1 = (b.walk r s).1) → a = b := by
      intro a b hn hw
      cases a with | mk n1 w1 s1 c1 =>
      cases b with | mk n2 w2 s2 c2 =>
      dsimp only at hn hw
      have hneq : n1 = n2 := Fin.ext hn
      subst hneq
      congr 1
      funext r s
      exact Fin.ext (hw r s)
    exact hct (by dsimp only [w] at hD_len; dsimp only; omega) (fun r s ↦ hu_eq r s)
  · have hsub_heq : ∀ {a b : ℕ} (hab : a = b)
        (f : Fin (a + 1) ↪ Fin n) (hf : f 0 = i)
        (g : Fin (b + 1) ↪ Fin n) (hg : g 0 = i),
        (∀ (k : ℕ) (hk : k < b + 1), f ⟨k, by omega⟩ = g ⟨k, hk⟩) →
        HEq (⟨f, hf⟩ : { φ : Fin (a + 1) ↪ Fin n // φ 0 = i })
            (⟨g, hg⟩ : { φ : Fin (b + 1) ↪ Fin n // φ 0 = i }) := by
      intro a b hab f hf g hg hfg
      subst hab
      exact heq_of_eq (Subtype.ext (Function.Embedding.ext fun k ↦ hfg k.1 k.isLt))
    refine hsub_heq ?_ _ _ _ _ fun k hk ↦ hget k hk
    dsimp only [w] at hD_len
    dsimp only
    omega

/-- **Exact canonicalization equivalence**: concrete $q$-tuples of length-$t$ walks in `Fin n`
starting at `i` (with $q \ge 1$) bijectively correspond to pairs `(γ, φ)` of a canonical
$(q, t)$-traversal `γ` and an injective labeling `φ : Fin γ.V ↪ Fin n` with `φ 0 = i`. -/
def walkTupleEquiv {q t n : ℕ} (hq : 1 ≤ q) (i : Fin n) :
    { w : Fin q → Fin (t + 1) → Fin n // ∀ r : Fin q, w r 0 = i } ≃
    Σ γ : CanonicalTraversal q t, { φ : Fin γ.V ↪ Fin n // φ 0 = i } where
  toFun := walkTupleToFun hq i
  invFun := fun ⟨γ, φ, hφ0⟩ ↦
    ⟨fun r s ↦ φ (γ.walk r s), fun r ↦ by dsimp only; rw [γ.starts_root r, hφ0]⟩
  left_inv := walkTupleToFun_left_inv hq i
  right_inv := walkTupleToFun_right_inv hq i

/-- Properties of a concrete walk tuple are preserved identically under `walkTupleEquiv`. -/
theorem walkTupleEquiv_props {q t n : ℕ} (hq : 1 ≤ q) (i : Fin n)
    (w : { w : Fin q → Fin (t + 1) → Fin n // ∀ r : Fin q, w r 0 = i }) :
    let γ := (walkTupleEquiv hq i w).1
    (γ.IsNonBacktracking ↔ ∀ r : Fin q, IsNBWalk (w.1 r)) ∧
    (γ.IsLoopFree ↔ ∀ r : Fin q, IsLoopFreeWalk (w.1 r)) ∧
    (γ.IsNonFullForward ↔ ∀ r : Fin q, ¬ Function.Injective (w.1 r)) := by
  set res := walkTupleEquiv hq i w
  have hw : ∀ r s, w.1 r s = res.2.1 (res.1.walk r s) := fun r s ↦ by
    have := congrFun (congrFun (congrArg Subtype.val ((walkTupleEquiv hq i).left_inv w)) r) s
    exact this.symm
  have hinj := res.2.1.injective
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h r k hk heq; exact h r k hk (hinj (by rw [← hw, ← hw]; exact heq))
    · intro h r k hk heq; exact h r k hk (by rw [hw, hw, heq])
  · constructor
    · intro h r k heq; exact h r k (hinj (by rw [← hw, ← hw]; exact heq))
    · intro h r k heq; exact h r k (by rw [hw, hw, heq])
  · constructor
    · intro h r hwinj
      exact h r fun a b hab ↦ hwinj (by rw [hw, hw, hab])
    · intro h r huinj
      exact h r fun a b hab ↦ huinj (hinj (by rw [← hw, ← hw]; exact hab))

/-- The inverse of `walkTupleEquiv` maps `(γ, φ)` to the walk tuple `fun r s ↦ φ (γ.walk r s)`. -/
theorem walkTupleEquiv_symm_apply {q t n : ℕ} (hq : 1 ≤ q) (i : Fin n)
    (y : Σ γ : CanonicalTraversal q t, { φ : Fin γ.V ↪ Fin n // φ 0 = i })
    (r : Fin q) (s : Fin (t + 1)) :
    ((walkTupleEquiv hq i).symm y).1 r s = y.2.1 (y.1.walk r s) := by
  unfold walkTupleEquiv; rfl

end Papers.arxiv_2404_07881

end
