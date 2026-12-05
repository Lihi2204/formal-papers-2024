module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Grosof, Yige Hong, Mor
   Harchol-Balter, "Analysis of Markovian Arrivals and Service with Applications to Intermittent
   Overload", arXiv:2405.04102 (v1), https://arxiv.org/abs/2405.04102. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04102.Defs

/-!
# MAMS Kernel Boundedness, Irreducibility, and Lyapunov Exponential Moments

This module establishes the pure-jump structural properties of the 3D MAMS process
$(Q(t), Y_A(t), Y_C(t))$ on $\mathbb{N} \times A \times C$ and the exponential stationary moment
criterion from Appendix C of `arXiv:2405.04102v1`:

1. **Bounded jump rates and local finiteness** (`MamsQueue.uniformRateBound`,
   `MamsQueue.isBoundedJumpKernel_jumpKernel`, `MamsQueue.finite_jumpKernel_out`,
   `MamsQueue.finite_jumpKernel_in`).
2. **Full 3D irreducibility** (`MamsQueue.jumpKernel_irreducible`): positive-rate reachability
   across $\mathbb{N} \times A \times C$ via phase connectivity, completion-cycle draining, and
   discrete intermediate-value suffix walks.
3. **Lyapunov exponential moment bound and one-sided jump counterexample**
   (`lyapunov_moment_bound`, `MamsQueue.lyapunov_moment_bound`, `resetModulatedKernel`,
   `resetModulatedDist`, `not_lyapunov_moment_bound_of_oneSidedJump`).

All declarations in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_04102.MamsQueue.uniformRateBound`,
  `Papers.arxiv_2405_04102.MamsQueue.isBoundedJumpKernel_jumpKernel`
* `Papers.arxiv_2405_04102.MamsQueue.finite_jumpKernel_out`,
  `Papers.arxiv_2405_04102.MamsQueue.finite_jumpKernel_in`,
  `Papers.arxiv_2405_04102.MamsQueue.jumpKernel_irreducible`
* `Papers.arxiv_2405_04102.lyapunov_moment_bound`,
  `Papers.arxiv_2405_04102.MamsQueue.lyapunov_moment_bound`
* `Papers.arxiv_2405_04102.resetModulatedKernel`,
  `Papers.arxiv_2405_04102.resetModulatedDist`,
  `Papers.arxiv_2405_04102.not_lyapunov_moment_bound_of_oneSidedJump`

## Source correspondence

* `arXiv:2405.04102v1`, Appendix C (`\label{app:lemma-generator-drift}`,
  `appendix_lemmas.tex:224-255`):
  - `\label{lem:drift-lemma-mams}` (uniform transition-rate bound):
    `MamsQueue.uniformRateBound`, `MamsQueue.isBoundedJumpKernel_jumpKernel`.
  - 3D irreducibility and local finiteness on $\mathbb{N} \times A \times C$:
    `MamsQueue.jumpKernel_irreducible`, `MamsQueue.finite_jumpKernel_out`,
    `MamsQueue.finite_jumpKernel_in`.
  - `\label{lem:lyapunov-moment-bound}`: `lyapunov_moment_bound`,
    `MamsQueue.lyapunov_moment_bound`, `not_lyapunov_moment_bound_of_oneSidedJump`.

## Formalization Notes

* In `arXiv:2405.04102v1`, Lemma C.1 (`\label{lem:lyapunov-moment-bound}`,
  `appendix_lemmas.tex:243-254`, restating Theorem 2.3 of B. Hajek, *Adv. in Appl. Probab.* 14
  (1982), 502–525), display (`\label{eq:check-bounded-jump}`, `appendix_lemmas.tex:251`) states
  the one-sided upward jump bound $V(q', j_A, j_C) - V(q, i_A, i_C) \le d$ rather than the
  two-sided bounded-jump condition $|V(q', j_A, j_C) - V(q, i_A, i_C)| \le d$ (or downward tail
  majorization as in Hajek 1982, Condition C1). Without downward jump control, unbounded resets
  can produce uniform negative drift while stationary moments diverge: `resetModulatedKernel` and
  `resetModulatedDist` on $\mathbb{N} \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ with
  $V(q, i_A, i_C) = q$ satisfy all literal hypotheses of Lemma C.1 ($\Lambda = 4$, $b = 3$,
  $\gamma = 1 / 2$, $d = 1$), yet $\sum_s \pi(s) e^{\theta V(s)} = \infty$ for every $\theta > 0$
  (`not_lyapunov_moment_bound_of_oneSidedJump`). For the MAMS queue itself, queue length changes
  by at most $1$ in either direction per jump, so `lyapunov_moment_bound` applies unchanged.
-/

public section

namespace Papers.arxiv_2405_04102

open ProbabilityTheory

/-! ### 1. Bounded jump kernel and local finiteness of the MAMS process -/

section BoundedKernel

variable {A C : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype C] [DecidableEq C] [Nonempty C] (M : MamsQueue A C)

/-- Uniform upper bound $\sum_{i_A \in A} r_{i_A,\cdot,\cdot} +
\sum_{i_C \in C} s_{i_C,\cdot,\cdot}$ on the outgoing jump rates of the MAMS process. -/
noncomputable def MamsQueue.uniformRateBound : ℝ :=
  (∑ iA : A, M.arr.totalRate iA) + ∑ iC : C, M.comp.totalRate iC

theorem MamsQueue.uniformRateBound_def :
    M.uniformRateBound = (∑ iA : A, M.arr.totalRate iA) + ∑ iC : C, M.comp.totalRate iC := by
  rfl

/-- Nonnegativity of `MamsQueue.uniformRateBound`. -/
theorem MamsQueue.uniformRateBound_nonneg : 0 ≤ M.uniformRateBound :=
  add_nonneg (Finset.sum_nonneg fun iA _ ↦ M.arr.totalRate_nonneg iA)
    (Finset.sum_nonneg fun iC _ ↦ M.comp.totalRate_nonneg iC)

/-- Nonnegativity of every entry of `MamsQueue.jumpKernel`. -/
theorem MamsQueue.jumpKernel_nonneg (s s' : ℕ × A × C) : 0 ≤ M.jumpKernel s s' := by
  rw [M.jumpKernel_def]
  split_ifs with hss
  · exact le_rfl
  · refine add_nonneg (Finset.sum_nonneg fun jA _ ↦ Finset.sum_nonneg fun a _ ↦ ?_)
      (Finset.sum_nonneg fun jC _ ↦ Finset.sum_nonneg fun c _ ↦ ?_)
    · split_ifs <;> [exact M.arr.rate_nonneg s.2.1 jA a; exact le_rfl]
    · split_ifs <;> [exact M.comp.rate_nonneg s.2.2 jC c; exact le_rfl]

@[simp, grind =] theorem MamsQueue.jumpKernel_diag (s : ℕ × A × C) :
    M.jumpKernel s s = 0 := by
  rw [M.jumpKernel_def]; simp

/-- Row summability of `MamsQueue.jumpKernel` from each state $s$. -/
theorem MamsQueue.summable_jumpKernel (s : ℕ × A × C) : Summable (M.jumpKernel s) :=
  summable_of_ne_finset_zero (s := mamsOutFinset s) (M.jumpKernel_eq_zero_of_notMem_outFinset s)

/-- Total outgoing jump rate from $(q, i_A, i_C)$ is at most
$r_{i_A,\cdot,\cdot} + s_{i_C,\cdot,\cdot}$. -/
theorem MamsQueue.countableExitRate_jumpKernel_le_add (s : ℕ × A × C) :
    countableExitRate M.jumpKernel s ≤ M.arr.totalRate s.2.1 + M.comp.totalRate s.2.2 := by
  let F : Finset (ℕ × A × C) := mamsOutFinset s
  rw [countableExitRate_apply, tsum_eq_sum (s := F) (M.jumpKernel_eq_zero_of_notMem_outFinset s)]
  have hpt : ∀ s' ∈ F, M.jumpKernel s s' ≤
      (∑ jA : A, ∑ a : Fin 2,
        if (s.1 + a.val, jA, s.2.2) = s' then M.arr.rate s.2.1 jA a else 0) +
      (∑ jC : C, ∑ c : Fin 2,
        if (postCompQueue s.1 c.val, s.2.1, jC) = s' then M.comp.rate s.2.2 jC c else 0) := by
    intro s' _
    rw [M.jumpKernel_def]
    split_ifs with hss
    · refine add_nonneg (Finset.sum_nonneg fun jA _ ↦ Finset.sum_nonneg fun a _ ↦ ?_)
        (Finset.sum_nonneg fun jC _ ↦ Finset.sum_nonneg fun c _ ↦ ?_)
      · split_ifs <;> [exact M.arr.rate_nonneg s.2.1 jA a; exact le_rfl]
      · split_ifs <;> [exact M.comp.rate_nonneg s.2.2 jC c; exact le_rfl]
    · exact le_rfl
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm, MarkovEventChain.totalRate_def]
    refine Finset.sum_le_sum fun jA _ ↦ ?_
    rw [Finset.sum_comm, MarkovEventChain.pairRate_apply, ← Fin.sum_univ_two]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.sum_ite_eq F (s.1 + a.val, jA, s.2.2) (fun _ ↦ M.arr.rate s.2.1 jA a)]
    split_ifs <;> [exact le_rfl; exact M.arr.rate_nonneg s.2.1 jA a]
  · rw [Finset.sum_comm, MarkovEventChain.totalRate_def]
    refine Finset.sum_le_sum fun jC _ ↦ ?_
    rw [Finset.sum_comm, MarkovEventChain.pairRate_apply, ← Fin.sum_univ_two]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [Finset.sum_ite_eq F (postCompQueue s.1 c.val, s.2.1, jC)
      (fun _ ↦ M.comp.rate s.2.2 jC c)]
    split_ifs <;> [exact le_rfl; exact M.comp.rate_nonneg s.2.2 jC c]

/-- `MamsQueue.jumpKernel` is a uniformly bounded pure-jump rate kernel with upper bound
`MamsQueue.uniformRateBound`. -/
theorem MamsQueue.isBoundedJumpKernel_jumpKernel :
    IsBoundedJumpKernel M.jumpKernel M.uniformRateBound := by
  refine ⟨M.uniformRateBound_nonneg, M.jumpKernel_nonneg, M.jumpKernel_diag,
    M.summable_jumpKernel, fun s ↦ (M.countableExitRate_jumpKernel_le_add s).trans ?_⟩
  rw [uniformRateBound_def]
  exact add_le_add
    (Finset.single_le_sum (fun iA _ ↦ M.arr.totalRate_nonneg iA) (Finset.mem_univ s.2.1))
    (Finset.single_le_sum (fun iC _ ↦ M.comp.totalRate_nonneg iC) (Finset.mem_univ s.2.2))

/-- Every state $s \in \mathbb{N} \times A \times C$ has only finitely many positive-rate outgoing
targets under `MamsQueue.jumpKernel`. -/
theorem MamsQueue.finite_jumpKernel_out (s : ℕ × A × C) :
    {s' | 0 < M.jumpKernel s s'}.Finite := by
  refine (mamsOutFinset s).finite_toSet.subset fun s' hs' ↦ ?_
  by_contra hnot
  exact lt_irrefl (0 : ℝ) (M.jumpKernel_eq_zero_of_notMem_outFinset s s' hnot ▸ hs')

/-- Every target state $s' \in \mathbb{N} \times A \times C$ has only finitely many positive-rate
incoming predecessors under `MamsQueue.jumpKernel`. -/
theorem MamsQueue.finite_jumpKernel_in (s' : ℕ × A × C) :
    {s | 0 < M.jumpKernel s s'}.Finite := by
  let B : Finset (ℕ × A × C) :=
    Finset.range (s'.1 + 2) ×ˢ (Finset.univ : Finset A) ×ˢ (Finset.univ : Finset C)
  refine B.finite_toSet.subset fun s hs ↦ ?_
  have hlt : s.1 < s'.1 + 2 := by
    by_contra hnot
    have hA : ∀ jA : A, ∀ a : Fin 2, (s.1 + a.val, jA, s.2.2) ≠ s' := fun _ a heq ↦ by
      have hq := congr_arg Prod.fst heq; omega
    have hC : ∀ jC : C, ∀ c : Fin 2, (postCompQueue s.1 c.val, s.2.1, jC) ≠ s' := fun _ c heq ↦ by
      have hq := congr_arg Prod.fst heq
      have hc2 : c.val < 2 := c.isLt
      rw [postCompQueue_def] at hq
      split_ifs at hq <;> omega
    have hz : M.jumpKernel s s' = 0 := by
      rw [M.jumpKernel_def]; split_ifs <;> simp [hA, hC]
    exact lt_irrefl (0 : ℝ) (hz ▸ hs)
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt,
    Finset.mem_product.mpr ⟨Finset.mem_univ s.2.1, Finset.mem_univ s.2.2⟩⟩)

end BoundedKernel

/-! ### 2. Full 3D irreducibility of `MamsQueue.jumpKernel` -/

section Irreducibility

section EventWalk

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

private inductive EventWalk (E : MarkovEventChain S) : S → S → ℕ → Prop
  | nil (i : S) : EventWalk E i i 0
  | cons {i j k : S} {a : Fin 2} {n : ℕ}
      (hr : 0 < E.rate i j a) (hw : EventWalk E j k n) : EventWalk E i k (a.val + n)

private lemma EventWalk.append {E : MarkovEventChain S} {i j k : S} {m n : ℕ}
    (h1 : EventWalk E i j m) (h2 : EventWalk E j k n) : EventWalk E i k (m + n) := by
  induction h1 with
  | nil _ => simpa only [zero_add] using h2
  | @cons _ _ _ a m' hr _ ih => rw [add_assoc]; exact EventWalk.cons hr (ih h2)

private lemma EventWalk.iterate_cycle {E : MarkovEventChain S} {i : S} {k : ℕ}
    (hc : EventWalk E i i k) : ∀ m : ℕ, EventWalk E i i (m * k)
  | 0 => by simpa only [zero_mul] using EventWalk.nil i
  | m + 1 => by rw [Nat.add_mul, one_mul]; exact (hc.iterate_cycle m).append hc

private lemma EventWalk.exists_suffix {E : MarkovEventChain S} {i j : S} {K : ℕ}
    (hw : EventWalk E i j K) : ∀ {r : ℕ}, r ≤ K → ∃ w : S, EventWalk E w j r := by
  induction hw with
  | nil u =>
    intro r hr
    exact ⟨u, Nat.eq_zero_of_le_zero hr ▸ EventWalk.nil u⟩
  | @cons u _ _ a n hr hw' ih =>
    intro r hrle
    by_cases hrn : r ≤ n
    · exact ih hrn
    · have ha2 : a.val < 2 := a.isLt
      have heq : r = a.val + n := by omega
      exact ⟨u, heq ▸ EventWalk.cons hr hw'⟩

private lemma EventWalk.exists_any (E : MarkovEventChain S) (u v : S) :
    ∃ n : ℕ, EventWalk E u v n := by
  have hreach := E.irreducible.reachable u v
  induction hreach with
  | refl => exact ⟨0, EventWalk.nil u⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, hw⟩ := ih
    have hQpos : 0 < phaseRateMatrix E.rate b c := hbc.2
    rw [phaseRateMatrix_offDiag E.rate hbc.1] at hQpos
    have hex : ∃ a : Fin 2, 0 < E.rate b c a := by by_contra! hle; linarith [hle 0, hle 1]
    obtain ⟨a, ha⟩ := hex
    exact ⟨n + (a.val + 0), hw.append (EventWalk.cons ha (EventWalk.nil c))⟩

private lemma MarkovEventChain.exists_pos_rate_one {E : MarkovEventChain S}
    (havg : 0 < E.avgRate) : ∃ u v : S, 0 < E.rate u v 1 := by
  by_contra! hle
  have hzero_rate : ∀ u v : S, E.rate u v 1 = 0 :=
    fun u v ↦ le_antisymm (hle u v) (E.rate_nonneg u v 1)
  have hzero_inst : ∀ u : S, E.instRate u = 0 := fun u ↦ by
    rw [MarkovEventChain.instRate_def]; simp [hzero_rate]
  have hzero_avg : E.avgRate = 0 := by rw [MarkovEventChain.avgRate_eq_sum]; simp [hzero_inst]
  exact lt_irrefl (0 : ℝ) (hzero_avg ▸ havg)

private lemma EventWalk.exists_cycle_pos {E : MarkovEventChain S} (havg : 0 < E.avgRate) (i : S) :
    ∃ k : ℕ, 1 ≤ k ∧ EventWalk E i i k := by
  obtain ⟨u, v, huv⟩ := MarkovEventChain.exists_pos_rate_one havg
  obtain ⟨n₁, hw₁⟩ := EventWalk.exists_any E i u
  obtain ⟨n₂, hw₂⟩ := EventWalk.exists_any E v i
  exact ⟨n₁ + (1 + n₂), by omega, hw₁.append (EventWalk.cons (a := 1) huv hw₂)⟩

private lemma EventWalk.exists_walk_ge {E : MarkovEventChain S} (havg : 0 < E.avgRate)
    (i j : S) (B : ℕ) : ∃ M : ℕ, B ≤ M ∧ EventWalk E i j M := by
  obtain ⟨k, hk, hc⟩ := EventWalk.exists_cycle_pos havg i
  obtain ⟨n₀, hw⟩ := EventWalk.exists_any E i j
  have h1 : B * 1 ≤ B * k := Nat.mul_le_mul_left B hk
  exact ⟨B * k + n₀, by omega, (hc.iterate_cycle B).append hw⟩

private lemma EventWalk.exists_walk_exact_end {E : MarkovEventChain S} (havg : 0 < E.avgRate)
    (j : S) (N : ℕ) : ∃ w : S, EventWalk E w j N := by
  obtain ⟨k, hk, hc⟩ := EventWalk.exists_cycle_pos havg j
  obtain ⟨w, hsuf⟩ := hc.exists_suffix (Nat.mod_lt N (by omega)).le
  have hdiv : N % k + (N / k) * k = N := by rw [Nat.mul_comm, Nat.mod_add_div]
  exact ⟨w, hdiv ▸ hsuf.append (hc.iterate_cycle (N / k))⟩

end EventWalk

section MamsWalkLift

variable {A C : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype C] [DecidableEq C] [Nonempty C] (M : MamsQueue A C)

private lemma le_double_sum_of_nonneg {α β : Type*} [Fintype α] [Fintype β]
    {g : α → β → ℝ} (hnn : ∀ i j, 0 ≤ g i j) (i₀ : α) (j₀ : β) :
    g i₀ j₀ ≤ ∑ i : α, ∑ j : β, g i j :=
  (Finset.single_le_sum (fun j _ ↦ hnn i₀ j) (Finset.mem_univ j₀)).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ j : β, g i j)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j) (Finset.mem_univ i₀))

private lemma MamsQueue.reflTransGen_step_arr {iA jA : A} {a : Fin 2}
    (hr : 0 < M.arr.rate iA jA a) (q : ℕ) (iC : C) :
    Relation.ReflTransGen (fun u v ↦ 0 < M.jumpKernel u v)
      (q, iA, iC) (q + a.val, jA, iC) := by
  by_cases heq : (q + a.val, jA, iC) = (q, iA, iC)
  · rw [heq]
  · refine Relation.ReflTransGen.single ?_
    rw [M.jumpKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    have hsumC : 0 ≤ ∑ jC : C, ∑ c : Fin 2,
        if (postCompQueue q c.val, iA, jC) = (q + a.val, jA, iC) then M.comp.rate iC jC c
        else 0 :=
      Finset.sum_nonneg fun jC _ ↦ Finset.sum_nonneg fun c _ ↦ by
        split_ifs <;> [exact M.comp.rate_nonneg iC jC c; exact le_rfl]
    have hsumA := le_double_sum_of_nonneg
      (g := fun kA (b : Fin 2) ↦
        if (q + b.val, kA, iC) = (q + a.val, jA, iC) then M.arr.rate iA kA b else 0)
      (fun kA b ↦ by split_ifs <;> [exact M.arr.rate_nonneg iA kA b; exact le_rfl]) jA a
    simp only [↓reduceIte] at hsumA
    linarith

private lemma MamsQueue.reflTransGen_step_comp {iC jC : C} {c : Fin 2}
    (hr : 0 < M.comp.rate iC jC c) (q : ℕ) (iA : A) :
    Relation.ReflTransGen (fun u v ↦ 0 < M.jumpKernel u v)
      (q, iA, iC) (postCompQueue q c.val, iA, jC) := by
  by_cases heq : (postCompQueue q c.val, iA, jC) = (q, iA, iC)
  · rw [heq]
  · refine Relation.ReflTransGen.single ?_
    rw [M.jumpKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    have hsumA : 0 ≤ ∑ jA : A, ∑ a : Fin 2,
        if (q + a.val, jA, iC) = (postCompQueue q c.val, iA, jC) then M.arr.rate iA jA a
        else 0 :=
      Finset.sum_nonneg fun jA _ ↦ Finset.sum_nonneg fun a _ ↦ by
        split_ifs <;> [exact M.arr.rate_nonneg iA jA a; exact le_rfl]
    have hsumC := le_double_sum_of_nonneg
      (g := fun kC (b : Fin 2) ↦
        if (postCompQueue q b.val, iA, kC) = (postCompQueue q c.val, iA, jC) then
          M.comp.rate iC kC b else 0)
      (fun kC b ↦ by split_ifs <;> [exact M.comp.rate_nonneg iC kC b; exact le_rfl]) jC c
    simp only [↓reduceIte] at hsumC
    linarith

private lemma MamsQueue.lift_arr_walk {iA jA : A} {n : ℕ} (hw : EventWalk M.arr iA jA n)
    (q : ℕ) (iC : C) :
    Relation.ReflTransGen (fun u v ↦ 0 < M.jumpKernel u v) (q, iA, iC) (q + n, jA, iC) := by
  induction hw generalizing q with
  | nil _ => simp only [add_zero]; exact Relation.ReflTransGen.refl
  | @cons _ _ _ a _ hr _ ih =>
    rw [← add_assoc]; exact (M.reflTransGen_step_arr hr q iC).trans (ih (q + a.val))

private lemma MamsQueue.lift_comp_walk_drain {iC jC : C} {n : ℕ} (hw : EventWalk M.comp iC jC n) :
    ∀ {q : ℕ}, q ≤ n → ∀ iA : A,
      Relation.ReflTransGen (fun u v ↦ 0 < M.jumpKernel u v) (q, iA, iC) (0, iA, jC) := by
  induction hw with
  | nil _ =>
    intro q hq iA
    exact Nat.eq_zero_of_le_zero hq ▸ Relation.ReflTransGen.refl
  | @cons _ _ _ c m hr _ ih =>
    intro q hq iA
    have hpost : postCompQueue q c.val ≤ m := by rw [postCompQueue_def]; split_ifs <;> omega
    exact (M.reflTransGen_step_comp hr q iA).trans (ih hpost iA)

private lemma MamsQueue.lift_comp_walk_sub {wC jC : C} {n : ℕ} (hw : EventWalk M.comp wC jC n)
    (q' : ℕ) (jA : A) :
    Relation.ReflTransGen (fun u v ↦ 0 < M.jumpKernel u v) (q' + n, jA, wC) (q', jA, jC) := by
  induction hw with
  | nil _ => simp only [add_zero]; exact Relation.ReflTransGen.refl
  | @cons _ _ _ c m hr _ ih =>
    have hpost : postCompQueue (q' + (c.val + m)) c.val = q' + m := by
      rw [postCompQueue_def]; split_ifs <;> omega
    have hstep := M.reflTransGen_step_comp hr (q' + (c.val + m)) jA
    rw [hpost] at hstep
    exact hstep.trans ih

/-- Full 3D irreducibility of `MamsQueue.jumpKernel` on $\mathbb{N} \times A \times C$: every
state $s$ reaches every state $s'$ via a finite sequence of positive-rate transitions. -/
theorem MamsQueue.jumpKernel_irreducible :
    ∀ s s' : ℕ × A × C, Relation.ReflTransGen (fun u v ↦ 0 < M.jumpKernel u v) s s' := by
  rintro ⟨q, iA, iC⟩ ⟨q', jA, jC⟩
  have hcomp_pos : 0 < M.comp.avgRate := M.compRate_def ▸ M.compRate_pos
  obtain ⟨mA, hmA, hwA⟩ := EventWalk.exists_walk_ge M.arrRate_pos iA jA q'
  let N : ℕ := mA - q'
  obtain ⟨wC, hwC_exact⟩ := EventWalk.exists_walk_exact_end hcomp_pos jC N
  obtain ⟨mC, hmC, hwC_drain⟩ := EventWalk.exists_walk_ge hcomp_pos iC wC q
  have h1 := M.lift_comp_walk_drain hwC_drain hmC iA
  have h2 := M.lift_arr_walk hwA 0 wC
  have hmA_eq : 0 + mA = q' + N := by omega
  rw [hmA_eq] at h2
  exact (h1.trans h2).trans (M.lift_comp_walk_sub hwC_exact q' jA)

end MamsWalkLift

end Irreducibility

/-! ### 3. Exponential Lyapunov moment bound and one-sided jump counterexample -/

section LyapunovMoment

/-- Repaired exponential stationary moment bound on $\mathbb{N} \times A \times C$: for any
uniformly bounded jump kernel $K$, stationary distribution $\pi$, and nonnegative Lyapunov
function $V$ having uniform negative drift outside $\{V < b\}$ and two-sided bounded jumps
$|V(s') - V(s)| \le d$ on active transitions $K(s, s') > 0$, there exists $\theta > 0$ such that
$\sum_s \pi(s) e^{\theta V(s)} < \infty$. -/
theorem lyapunov_moment_bound {A C : Type*}
    {K : (ℕ × A × C) → (ℕ × A × C) → ℝ} {Λ : ℝ} {π V : ℕ × A × C → ℝ} {b γ d : ℝ}
    (hK : IsBoundedJumpKernel K Λ) (hπ : IsCountableJumpStationary K π)
    (hV_nn : ∀ s, 0 ≤ V s) (hb : 0 < b) (hγ : 0 < γ) (hd : 0 < d)
    (hdrift : ∀ s, b ≤ V s → countableJumpGen K V s ≤ -γ)
    (hjump : ∀ s s', 0 < K s s' → |V s' - V s| ≤ d) :
    ∃ θ > 0, Summable (fun s ↦ π s * Real.exp (θ * V s)) :=
  exists_pos_summable_mul_exp_of_lyapunov hK hπ hV_nn hb hγ hd hdrift hjump

/-- Specialization of `lyapunov_moment_bound` to `MamsQueue.jumpKernel` and `MamsQueue.gen`. -/
theorem MamsQueue.lyapunov_moment_bound {A C : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype C] [DecidableEq C] [Nonempty C] (M : MamsQueue A C)
    {π V : ℕ × A × C → ℝ} {b γ d : ℝ}
    (hπ : IsCountableJumpStationary M.jumpKernel π)
    (hV_nn : ∀ s, 0 ≤ V s) (hb : 0 < b) (hγ : 0 < γ) (hd : 0 < d)
    (hdrift : ∀ s, b ≤ V s → M.gen V s ≤ -γ)
    (hjump : ∀ s s', 0 < M.jumpKernel s s' → |V s' - V s| ≤ d) :
    ∃ θ > 0, Summable (fun s ↦ π s * Real.exp (θ * V s)) :=
  exists_pos_summable_mul_exp_of_lyapunov M.isBoundedJumpKernel_jumpKernel hπ hV_nn hb hγ hd
    (fun s hs ↦ M.gen_def V s ▸ hdrift s hs) hjump

/-- Off-diagonal pure-jump rate kernel on $\mathbb{N} \times \mathrm{Fin}\,2 \times
\mathrm{Fin}\,2$ combining `ProbabilityTheory.resetBirthRate` along the queue coordinate with
independent rate-$1$ phase flips on each $\mathrm{Fin}\,2$ coordinate. -/
noncomputable def resetModulatedKernel (s s' : ℕ × Fin 2 × Fin 2) : ℝ :=
  if s.2.1 = s'.2.1 ∧ s.2.2 = s'.2.2 then resetBirthRate s.1 s'.1
  else if s.1 = s'.1 ∧ s'.2.1 = 1 - s.2.1 ∧ s.2.2 = s'.2.2 then 1
  else if s.1 = s'.1 ∧ s.2.1 = s'.2.1 ∧ s'.2.2 = 1 - s.2.2 then 1
  else 0

theorem resetModulatedKernel_def (s s' : ℕ × Fin 2 × Fin 2) :
    resetModulatedKernel s s' =
      if s.2.1 = s'.2.1 ∧ s.2.2 = s'.2.2 then resetBirthRate s.1 s'.1
      else if s.1 = s'.1 ∧ s'.2.1 = 1 - s.2.1 ∧ s.2.2 = s'.2.2 then 1
      else if s.1 = s'.1 ∧ s.2.1 = s'.2.1 ∧ s'.2.2 = 1 - s.2.2 then 1
      else 0 := by rfl

/-- Product stationary probability mass function $\pi(q, i_A, i_C) = \pi_0(q) / 4$ on
$\mathbb{N} \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ for `resetModulatedKernel`. -/
noncomputable def resetModulatedDist (s : ℕ × Fin 2 × Fin 2) : ℝ :=
  resetBirthDist s.1 * (1 / 4 : ℝ)

theorem resetModulatedDist_def :
    resetModulatedDist = fun s : ℕ × Fin 2 × Fin 2 ↦ resetBirthDist s.1 * (1 / 4 : ℝ) := by rfl

@[simp, grind =] theorem resetModulatedDist_apply (s : ℕ × Fin 2 × Fin 2) :
    resetModulatedDist s = resetBirthDist s.1 * (1 / 4 : ℝ) := by rfl

private lemma fin_two_eq_one_sub_iff (i j : Fin 2) : j = 1 - i ↔ i ≠ j := by
  revert i j; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> decide

private lemma fin_two_eq_one_sub_comm (i j : Fin 2) : j = 1 - i ↔ i = 1 - j := by
  rw [fin_two_eq_one_sub_iff, fin_two_eq_one_sub_iff, ne_comm]

private lemma resetModulatedKernel_eq_add (s s' : ℕ × Fin 2 × Fin 2) :
    resetModulatedKernel s s' =
      (if s'.2 = s.2 then resetBirthRate s.1 s'.1 else 0) +
      (if s' = (s.1, 1 - s.2.1, s.2.2) then 1 else 0) +
      (if s' = (s.1, s.2.1, 1 - s.2.2) then 1 else 0) := by
  rcases s with ⟨q, iA, iC⟩; rcases s' with ⟨q', jA, jC⟩
  rw [resetModulatedKernel_def]; simp only [Prod.ext_iff]
  by_cases hq : q = q' <;> (revert iA iC jA jC; simp [Fin.forall_fin_two, hq, eq_comm])

private lemma hasSum_fiber_prod {β : Type*} [DecidableEq β] (b : β) {f : ℕ → ℝ} {a : ℝ}
    (hf : HasSum f a) :
    HasSum (fun x : ℕ × β ↦ if x.2 = b then f x.1 else 0) a := by
  let emb : ℕ → ℕ × β := fun n ↦ (n, b)
  let fb : ℕ × β → ℝ := fun x ↦ if x.2 = b then f x.1 else 0
  have hinj : Function.Injective emb := fun _ _ heq ↦ congr_arg Prod.fst heq
  have hsupp : ∀ x : ℕ × β, x ∉ Set.range emb → fb x = 0 := fun x hx ↦ by
    have hne : x.2 ≠ b := fun hb ↦ hx ⟨x.1, Prod.ext rfl hb.symm⟩
    simp [fb, hne]
  have hcomp : fb ∘ emb = f := by ext n; simp [fb, emb]
  exact (hinj.hasSum_iff hsupp).mp (hcomp.symm ▸ hf)

private lemma hasSum_resetModulatedKernel_row (s : ℕ × Fin 2 × Fin 2) :
    HasSum (resetModulatedKernel s) (countableExitRate resetBirthRate s.1 + 2) := by
  have hsum := ((hasSum_fiber_prod s.2
    (isBoundedJumpKernel_resetBirthRate.hasSum_exitRate s.1)).add
    (hasSum_ite_eq (s.1, 1 - s.2.1, s.2.2) (1 : ℝ))).add
    (hasSum_ite_eq (s.1, s.2.1, 1 - s.2.2) (1 : ℝ))
  have hfn : (fun s' : ℕ × Fin 2 × Fin 2 ↦
      (if s'.2 = s.2 then resetBirthRate s.1 s'.1 else 0) +
      (if s' = (s.1, 1 - s.2.1, s.2.2) then (1 : ℝ) else 0) +
      (if s' = (s.1, s.2.1, 1 - s.2.2) then (1 : ℝ) else 0)) = resetModulatedKernel s :=
    funext fun s' ↦ (resetModulatedKernel_eq_add s s').symm
  have hval : countableExitRate resetBirthRate s.1 + 1 + 1 =
      countableExitRate resetBirthRate s.1 + 2 := by ring
  rwa [hfn, hval] at hsum

private lemma isBoundedJumpKernel_resetModulatedKernel :
    IsBoundedJumpKernel resetModulatedKernel 4 := by
  refine ⟨by norm_num, fun s s' ↦ ?_, fun s ↦ ?_,
    fun s ↦ (hasSum_resetModulatedKernel_row s).summable, fun s ↦ ?_⟩
  · rw [resetModulatedKernel_def]
    split_ifs <;> first | exact isBoundedJumpKernel_resetBirthRate.nonneg s.1 s'.1 | norm_num
  · rw [resetModulatedKernel_def]; simp [isBoundedJumpKernel_resetBirthRate.diag_zero s.1]
  · rw [countableExitRate_apply, (hasSum_resetModulatedKernel_row s).tsum_eq]
    linarith [isBoundedJumpKernel_resetBirthRate.exitRate_le s.1]

private lemma resetModulatedKernel_irreducible :
    ∀ s s' : ℕ × Fin 2 × Fin 2,
      Relation.ReflTransGen (fun u v ↦ 0 < resetModulatedKernel u v) s s' := by
  let R := fun u v : ℕ × Fin 2 × Fin 2 ↦ 0 < resetModulatedKernel u v
  have hto0 : ∀ (q : ℕ) (iA iC : Fin 2), Relation.ReflTransGen R (q, iA, iC) (0, iA, iC) := by
    rintro (_ | k) iA iC
    · exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ?_
      dsimp only [R]; rw [resetModulatedKernel_def]
      simp only [and_self, ↓reduceIte, resetBirthRate_succ_zero]
      positivity
  have hfrom0 : ∀ (q' : ℕ) (iA iC : Fin 2), Relation.ReflTransGen R (0, iA, iC) (q', iA, iC) := by
    intro q' iA iC
    induction q' with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      refine ih.tail ?_
      dsimp only [R]; rw [resetModulatedKernel_def]; simp only [and_self, ↓reduceIte]
      rcases n with _ | k <;> simp [resetBirthRate_zero_one, resetBirthRate_succ_succ]
  have hflipA : ∀ (q' : ℕ) (iA jA iC : Fin 2),
      Relation.ReflTransGen R (q', iA, iC) (q', jA, iC) := fun q' iA jA iC ↦ by
    rcases eq_or_ne iA jA with rfl | hne
    · exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ?_
      have hj := (fin_two_eq_one_sub_iff iA jA).mpr hne
      dsimp only [R]; rw [resetModulatedKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hj, rfl⟩ h]; norm_num
  have hflipC : ∀ (q' : ℕ) (jA iC jC : Fin 2),
      Relation.ReflTransGen R (q', jA, iC) (q', jA, jC) := fun q' jA iC jC ↦ by
    rcases eq_or_ne iC jC with rfl | hne
    · exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ?_
      have hj := (fin_two_eq_one_sub_iff iC jC).mpr hne
      dsimp only [R]; rw [resetModulatedKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hne,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl, hj⟩ h]; norm_num
  rintro ⟨q, iA, iC⟩ ⟨q', jA, jC⟩
  exact (((hto0 q iA iC).trans (hfrom0 q' iA iC)).trans (hflipA q' iA jA iC)).trans
    (hflipC q' jA iC jC)

private lemma isCountableJumpStationary_resetModulatedKernel :
    IsCountableJumpStationary resetModulatedKernel resetModulatedDist := by
  have hnn : ∀ s, 0 ≤ resetModulatedDist s := fun s ↦
    mul_nonneg (isCountableJumpStationary_resetBirthRate.nonneg s.1) (by norm_num)
  refine ⟨hnn, ?_, ?_⟩
  · have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin 2 × Fin 2))) fun p _ ↦
      hasSum_fiber_prod p (isCountableJumpStationary_resetBirthRate.hasSum_one.mul_right (1 / 4))
    have hfn : (fun s : ℕ × Fin 2 × Fin 2 ↦
        ∑ p : Fin 2 × Fin 2, if s.2 = p then resetBirthDist s.1 * (1 / 4 : ℝ) else 0) =
        resetModulatedDist := by ext s; simp [resetModulatedDist_apply]
    have hcard : (∑ _ : Fin 2 × Fin 2, (1 : ℝ) * (1 / 4 : ℝ)) = 1 := by
      rw [Finset.sum_const]; norm_num
    rwa [hfn, hcard] at hsum
  · intro s'
    rw [countableExitRate_apply, (hasSum_resetModulatedKernel_row s').tsum_eq]
    have hsum := ((hasSum_fiber_prod s'.2
      ((isCountableJumpStationary_resetBirthRate.global_balance s'.1).mul_right (1 / 4 : ℝ))).add
      (hasSum_ite_eq (s'.1, 1 - s'.2.1, s'.2.2) (resetModulatedDist s'))).add
      (hasSum_ite_eq (s'.1, s'.2.1, 1 - s'.2.2) (resetModulatedDist s'))
    have hiffA : ∀ s : ℕ × Fin 2 × Fin 2,
        s' = (s.1, 1 - s.2.1, s.2.2) ↔ s = (s'.1, 1 - s'.2.1, s'.2.2) := fun s ↦ by
      simp only [Prod.ext_iff, fin_two_eq_one_sub_comm s.2.1 s'.2.1, eq_comm]
    have hiffC : ∀ s : ℕ × Fin 2 × Fin 2,
        s' = (s.1, s.2.1, 1 - s.2.2) ↔ s = (s'.1, s'.2.1, 1 - s'.2.2) := fun s ↦ by
      simp only [Prod.ext_iff, fin_two_eq_one_sub_comm s.2.2 s'.2.2, eq_comm]
    have hfn : (fun s : ℕ × Fin 2 × Fin 2 ↦
        (if s.2 = s'.2 then (resetBirthDist s.1 * resetBirthRate s.1 s'.1) * (1 / 4 : ℝ) else 0) +
        (if s = (s'.1, 1 - s'.2.1, s'.2.2) then resetModulatedDist s' else 0) +
        (if s = (s'.1, s'.2.1, 1 - s'.2.2) then resetModulatedDist s' else 0)) =
        fun s ↦ resetModulatedDist s * resetModulatedKernel s s' := by
      ext s; rw [resetModulatedKernel_eq_add]
      simp only [hiffA s, hiffC s, eq_comm (a := s'.2), resetModulatedDist_apply, mul_add,
        mul_ite, mul_one, mul_zero]
      congr 1
      · congr 1
        · split_ifs <;> [ring; rfl]
        · split_ifs with h <;> [rw [congr_arg Prod.fst h]; rfl]
      · split_ifs with h <;> [rw [congr_arg Prod.fst h]; rfl]
    have hval : (resetBirthDist s'.1 * countableExitRate resetBirthRate s'.1) * (1 / 4 : ℝ) +
        resetModulatedDist s' + resetModulatedDist s' =
        resetModulatedDist s' * (countableExitRate resetBirthRate s'.1 + 2) := by
      rw [resetModulatedDist_apply]; ring
    rwa [hfn, hval] at hsum

private lemma countableJumpGen_resetModulatedKernel_fst_le {s : ℕ × Fin 2 × Fin 2}
    (hs : 3 ≤ (s.1 : ℝ)) :
    countableJumpGen resetModulatedKernel (fun u ↦ (u.1 : ℝ)) s ≤ -(1 / 2 : ℝ) := by
  rw [countableJumpGen_apply]
  let emb : ℕ → ℕ × Fin 2 × Fin 2 := fun n ↦ (n, s.2)
  have hinj : Function.Injective emb := fun _ _ heq ↦ congr_arg Prod.fst heq
  have hsupp : Function.support
      (fun s' : ℕ × Fin 2 × Fin 2 ↦ resetModulatedKernel s s' * ((s'.1 : ℝ) - (s.1 : ℝ))) ⊆
      Set.range emb := fun s' hs' ↦ by
    rw [Function.mem_support] at hs'
    by_contra hnot; apply hs'
    have hne : ¬ (s.2.1 = s'.2.1 ∧ s.2.2 = s'.2.2) :=
      fun ⟨h1, h2⟩ ↦ hnot ⟨s'.1, Prod.ext rfl (Prod.ext h1 h2)⟩
    rw [resetModulatedKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    split_ifs with h2 h3 <;> [simp [h2.1]; simp [h3.1]; simp]
  rw [← hinj.tsum_eq hsupp]
  have hpull : (fun n : ℕ ↦ resetModulatedKernel s (emb n) * (((emb n).1 : ℝ) - (s.1 : ℝ))) =
      fun n : ℕ ↦ resetBirthRate s.1 n * ((n : ℝ) - (s.1 : ℝ)) := by
    ext n; simp [emb, resetModulatedKernel_def]
  rw [hpull, ← countableJumpGen_apply]
  exact countableJumpGen_resetBirthRate_id_le hs

private lemma resetModulatedKernel_jump_upper_le {s s' : ℕ × Fin 2 × Fin 2}
    (hpos : 0 < resetModulatedKernel s s') : (s'.1 : ℝ) - (s.1 : ℝ) ≤ 1 := by
  rw [resetModulatedKernel_def] at hpos
  split_ifs at hpos with h1 h2 h3
  · exact resetBirthRate_jump_upper_le hpos
  · simp [h2.1]
  · simp [h3.1]
  · exact absurd hpos (lt_irrefl 0)

private lemma not_summable_resetModulatedDist_mul_exp {θ : ℝ} (hθ : 0 < θ) :
    ¬ Summable (fun s : ℕ × Fin 2 × Fin 2 ↦ resetModulatedDist s * Real.exp (θ * (s.1 : ℝ))) := by
  intro hsum
  have hinj : Function.Injective (fun n : ℕ ↦ (n, (0 : Fin 2), (0 : Fin 2))) :=
    fun _ _ heq ↦ congr_arg Prod.fst heq
  have hcomp := (hsum.comp_injective hinj).mul_left 4
  dsimp only [Function.comp] at hcomp
  have heq : (fun n : ℕ ↦ 4 * (resetModulatedDist (n, 0, 0) * Real.exp (θ * (n : ℝ)))) =
      fun n : ℕ ↦ resetBirthDist n * Real.exp (θ * (n : ℝ)) := by
    ext n; rw [resetModulatedDist_apply]; ring
  rw [heq] at hcomp
  exact not_summable_resetBirthDist_mul_exp hθ hcomp

/-- Genuine-carrier counterexample on $\mathbb{N} \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$
demonstrating that the one-sided upward jump condition $V(s') - V(s) \le d$ cannot replace the
two-sided bounded-jump condition $|V(s') - V(s)| \le d$ in `lyapunov_moment_bound`:
`resetModulatedKernel`, `resetModulatedDist`, and $V(q, i_A, i_C) = q$ satisfy uniform exit-rate
boundedness ($\Lambda = 4$), irreducibility, stationarity, nonnegativity, uniform negative drift
outside $\{V < 3\}$ ($\gamma = 1 / 2$), and one-sided bounded upward jumps ($d = 1$), yet
$\sum_s \pi(s) e^{\theta V(s)}$ diverges for every $\theta > 0$. -/
theorem not_lyapunov_moment_bound_of_oneSidedJump :
    let V : ℕ × Fin 2 × Fin 2 → ℝ := fun s ↦ (s.1 : ℝ)
    IsBoundedJumpKernel resetModulatedKernel 4 ∧
      (∀ s s', Relation.ReflTransGen (fun u v ↦ 0 < resetModulatedKernel u v) s s') ∧
      IsCountableJumpStationary resetModulatedKernel resetModulatedDist ∧
      (∀ s, 0 ≤ V s) ∧
      (∀ s, 3 ≤ V s → countableJumpGen resetModulatedKernel V s ≤ -(1 / 2 : ℝ)) ∧
      (∀ s s', 0 < resetModulatedKernel s s' → V s' - V s ≤ 1) ∧
      (∀ θ > 0, ¬ Summable (fun s ↦ resetModulatedDist s * Real.exp (θ * V s))) :=
  ⟨isBoundedJumpKernel_resetModulatedKernel, resetModulatedKernel_irreducible,
    isCountableJumpStationary_resetModulatedKernel, fun s ↦ Nat.cast_nonneg s.1,
    fun _ hs ↦ countableJumpGen_resetModulatedKernel_fst_le hs,
    fun _ _ hpos ↦ resetModulatedKernel_jump_upper_le hpos,
    fun _ hθ ↦ not_summable_resetModulatedDist_mul_exp hθ⟩

end LyapunovMoment

end Papers.arxiv_2405_04102
