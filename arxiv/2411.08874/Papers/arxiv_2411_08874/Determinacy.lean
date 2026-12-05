module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Aurojit Panda, Mooly Sagiv,
   Scott Shenker, "A Decidable Case of Query Determinacy: Project-Select Views",
   arXiv:2411.08874v1, https://arxiv.org/abs/2411.08874v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_08874.Defs

import Mathlib.Data.Set.Finite.Range

/-!
# Characterization of Project-Select View Determinacy (Theorem 1 of `arXiv:2411.08874`)

This module proves Theorem 1 (`\label{thm:determine}`, `main.tex`,
lines 210–235) following the hierarchically structured proof in Appendix A (`\label{sec:proof}`,
lines 260–534):

1. **Sufficiency** (`determines_of_forall_star`, Step `<1>1`): if condition $(\star)$ holds for
   every $1 \le i \le m$, then $\mathbf{V}$ determines $Q$ under unrestricted set semantics.
2. **Necessity with finite counterexample** (`exists_finite_counterexample_of_not_star`,
   Step `<1>2`): if $(\star)$ fails for some $k$, then there exist finite database instances
   $\mathbf{I}, \mathbf{I}'$ with $\mathbf{V}(\mathbf{I}) = \mathbf{V}(\mathbf{I}')$ and
   $Q(\mathbf{I}) \ne Q(\mathbf{I}')$.
3. **Equivalence and finite/unrestricted coincidence** (`determines_iff_forall_star`,
   `finiteDetermines_iff_forall_star`, `finiteDetermines_iff_determines`, Step `<1>3`).

## Main results

* `Papers.«arxiv-2411.08874».determines_of_forall_star`
* `Papers.«arxiv-2411.08874».exists_finite_counterexample_of_not_star`
* `Papers.«arxiv-2411.08874».determines_iff_forall_star`
* `Papers.«arxiv-2411.08874».finiteDetermines_iff_forall_star`
* `Papers.«arxiv-2411.08874».finiteDetermines_iff_determines`
-/

public section

namespace Papers.arxiv_2411_08874

universe u v

variable {m : ℕ} {Cols : Fin m → Type u} {D : Type v}

/-- Inductive hybrid-tuple construction (Appendix A, Step `<2>3`): assuming `starCondition` for
every relation and `views(I) = views(I')`, any witness tuple `t` in `I` with `q.pred t` and
`t[U] = s` can be progressively replaced at coordinates `0, …, ℓ - 1` by tuples from `I'` while
preserving `q.pred` and the projection `s`. -/
private theorem exists_hybrid_tuple {n : Fin m → ℕ}
    {views : ∀ i : Fin m, Fin (n i) → ProjectSelectView Cols D i}
    {q : PSJQuery Cols D}
    (hstar : ∀ i : Fin m, starCondition views q i)
    {I I' : DBInstance Cols D}
    (hviews : ∀ (i : Fin m) (j : Fin (n i)), (views i j).eval I = (views i j).eval I')
    {t : JoinedTuple Cols D}
    (ht_mem : ∀ i : Fin m, t i ∈ I i)
    (ht_pred : q.pred t)
    {s : q.proj → D}
    (ht_proj : joinedSubtuple q.proj t = s)
    (ℓ : ℕ) (hℓ : ℓ ≤ m) :
    ∃ u : JoinedTuple Cols D,
      (∀ i : Fin m, i.1 < ℓ → u i ∈ I' i) ∧
      (∀ i : Fin m, ℓ ≤ i.1 → u i = t i) ∧
      q.pred u ∧
      joinedSubtuple q.proj u = s := by
  induction ℓ with
  | zero =>
    -- Step <3>1: base case ℓ = 0 using the original tuple t.
    exact ⟨t, fun i hi ↦ (Nat.not_lt_zero i.1 hi).elim, fun _ _ ↦ rfl, ht_pred, ht_proj⟩
  | succ k ih =>
    -- Step <3>2: inductive step from k to k + 1 with relation index r = ⟨k, hk⟩.
    have hk_lt : k < m := Nat.lt_of_succ_le hℓ
    obtain ⟨u, hu_I', hu_tail, hu_pred, hu_proj⟩ := ih (Nat.le_of_succ_le hℓ)
    let r : Fin m := ⟨k, hk_lt⟩
    have hur : u r = t r := hu_tail r le_rfl
    -- Step <4>1: instantiate (⋆) at relation r with the hybrid tuple u.
    obtain ⟨j, hpred_ur, hall⟩ := (starCondition_iff.1 (hstar r)) u hu_pred
    have hpred_tr : (views r j).pred (t r) := hur ▸ hpred_ur
    -- Step <4>2 and <4>3: t_r[U_{r,j}] ∈ V_{r,j}(I) = V_{r,j}(I').
    have hmem_I : Set.domRestrict (views r j).proj (t r) ∈ (views r j).eval I :=
      ProjectSelectView.mem_eval_iff.2 ⟨t r, ht_mem r, hpred_tr, rfl⟩
    have hmem_I' : Set.domRestrict (views r j).proj (t r) ∈ (views r j).eval I' := by
      rwa [← hviews r j]
    -- Step <4>4: pick t_r' ∈ I'(R_r) satisfying Φ_{r,j}(t_r, t_r').
    obtain ⟨t', ht'_mem, ht'_pred, ht'_proj⟩ := ProjectSelectView.mem_eval_iff.1 hmem_I'
    have hphi : phi (views r j) (u r) t' := by
      rw [hur, phi_iff_domRestrict]
      exact ⟨ht'_pred, ht'_proj⟩
    -- Step <4>5: apply Ψ_{r,j}(u, t_r').
    obtain ⟨hu'_pred, hu'_proj⟩ := psi_iff.1 (hall t' hphi)
    refine ⟨Function.update u r t', ?_, ?_, hu'_pred, hu'_proj.trans hu_proj⟩
    · -- Step <4>6: C1 for k + 1.
      intro i hi
      by_cases hir : i = r
      · subst hir
        simpa only [Function.update_self] using ht'_mem
      · have hik : i.1 < k := by
          have hne : i.1 ≠ k := fun h ↦ hir (Fin.ext h)
          omega
        simpa only [Function.update_of_ne hir] using hu_I' i hik
    · -- Remaining tail coordinates i ≥ k + 1 still equal t_i.
      intro i hi
      have hir : i ≠ r := fun h ↦ by
        have : i.1 = k := congrArg Fin.val h
        omega
      simpa only [Function.update_of_ne hir] using hu_tail i (Nat.le_of_succ_le hi)

/-- Sufficiency direction of Theorem 1 (Appendix A, Step `<1>1`): if condition `(⋆)` holds for
every relation `i : Fin m`, then the view family `views` determines `q` under unrestricted set
semantics. -/
theorem determines_of_forall_star {n : Fin m → ℕ}
    {views : ∀ i : Fin m, Fin (n i) → ProjectSelectView Cols D i}
    {q : PSJQuery Cols D}
    (hstar : ∀ i : Fin m, starCondition views q i) :
    Determines views q := by
  have hsubset : ∀ I I' : DBInstance Cols D,
      (∀ (i : Fin m) (j : Fin (n i)), (views i j).eval I = (views i j).eval I') →
      q.eval I ⊆ q.eval I' := by
    intro I I' hviews s hs
    obtain ⟨t, ht_mem, ht_pred, ht_proj⟩ := PSJQuery.mem_eval_iff.1 hs
    obtain ⟨u, hu_I', _, hu_pred, hu_proj⟩ :=
      exists_hybrid_tuple hstar hviews ht_mem ht_pred ht_proj m le_rfl
    exact PSJQuery.mem_eval_iff.2 ⟨u, fun i ↦ hu_I' i i.2, hu_pred, hu_proj⟩
  rw [determines_iff]
  intro I I' hviews
  exact Set.Subset.antisymm (hsubset I I' hviews)
    (hsubset I' I fun i j ↦ (hviews i j).symm)

/-- Necessity direction of Theorem 1 with finite counterexample (Appendix A, Step `<1>2`): if
condition `(⋆)` fails for some relation `k : Fin m`, then there exist finite database instances
`I` and `I'` agreeing on every view in `views` but differing on `q`. -/
theorem exists_finite_counterexample_of_not_star {n : Fin m → ℕ}
    {views : ∀ i : Fin m, Fin (n i) → ProjectSelectView Cols D i}
    {q : PSJQuery Cols D} {k : Fin m}
    (hnot : ¬ starCondition views q k) :
    ∃ I I' : DBInstance Cols D,
      I.IsFinite ∧ I'.IsFinite ∧
      (∀ (i : Fin m) (j : Fin (n i)), (views i j).eval I = (views i j).eval I') ∧
      q.eval I ≠ q.eval I' := by
  classical
  -- Step <2>1: unpack ¬ starCondition views q k to obtain t and witnesses t'_{k,j}.
  rw [starCondition_iff] at hnot
  push Not at hnot
  obtain ⟨t, ht_pred, hfail⟩ := hnot
  have hex : ∀ j : Fin (n k), (views k j).pred (t k) →
      ∃ t' : Tuple Cols D k, phi (views k j) (t k) t' ∧ ¬ psi q k t t' := hfail
  -- Choose t'_{k,j} for each view j satisfied by t_k.
  let active := { j : Fin (n k) // (views k j).pred (t k) }
  let witness : active → Tuple Cols D k := fun j ↦ (hex j.1 j.2).choose
  have hwitness_phi : ∀ j : active, phi (views k j.1) (t k) (witness j) :=
    fun j ↦ (hex j.1 j.2).choose_spec.1
  have hwitness_not_psi : ∀ j : active, ¬ psi q k t (witness j) :=
    fun j ↦ (hex j.1 j.2).choose_spec.2
  -- Construct database instances I and I'.
  let Ik : Set (Tuple Cols D k) := Set.range witness
  let I : DBInstance Cols D := fun i ↦
    if h : i = k then h ▸ Ik else {t i}
  let I' : DBInstance Cols D := fun i ↦
    if h : i = k then h ▸ (Ik ∪ {t k}) else {t i}
  have hI_k : I k = Ik := by simp only [I, ↓reduceDIte]
  have hI'_k : I' k = Ik ∪ {t k} := by simp only [I', ↓reduceDIte]
  have hI_ne : ∀ {i : Fin m}, i ≠ k → I i = {t i} := fun hi ↦ by simp only [I, hi, ↓reduceDIte]
  have hI'_ne : ∀ {i : Fin m}, i ≠ k → I' i = {t i} := fun hi ↦ by simp only [I', hi, ↓reduceDIte]
  -- Finiteness of I and I'.
  have hIk_fin : Ik.Finite := Set.finite_range witness
  have hI_fin : I.IsFinite := by
    rw [DBInstance.isFinite_iff]
    intro i
    by_cases hi : i = k
    · subst hi
      simpa only [hI_k] using hIk_fin
    · simp only [hI_ne hi, Set.finite_singleton]
  have hI'_fin : I'.IsFinite := by
    rw [DBInstance.isFinite_iff]
    intro i
    by_cases hi : i = k
    · subst hi
      simpa only [hI'_k] using hIk_fin.union (Set.finite_singleton (t i))
    · simp only [hI'_ne hi, Set.finite_singleton]
  -- Step <2>2: V_{i,j}(I) = V_{i,j}(I') for all i, j.
  have hviews_eq : ∀ (i : Fin m) (j : Fin (n i)),
      (views i j).eval I = (views i j).eval I' := by
    intro i j
    by_cases hi : i = k
    · subst hi
      -- Case i = k: show mutual inclusion.
      apply Set.Subset.antisymm
      · -- Step <4>1: monotonicity from I(R_k) ⊆ I'(R_k).
        apply ProjectSelectView.eval_mono
        rw [hI_k, hI'_k]
        exact Set.subset_union_left
      · -- Step <4>2: reverse inclusion.
        intro s hs
        obtain ⟨x, hx, hx_pred, rfl⟩ := ProjectSelectView.mem_eval_iff.1 hs
        rw [hI'_k] at hx
        rcases hx with hx_Ik | rfl
        · exact ProjectSelectView.mem_eval_iff.2 ⟨x, hI_k ▸ hx_Ik, hx_pred, rfl⟩
        · -- Step <5>2: x = t_k and θ_{k,j}(t_k) holds.
          let ja : active := ⟨j, hx_pred⟩
          have hmem : witness ja ∈ I i := by
            rw [hI_k]
            exact ⟨ja, rfl⟩
          obtain ⟨hw_pred, hw_proj⟩ := phi_iff_domRestrict.1 (hwitness_phi ja)
          exact ProjectSelectView.mem_eval_iff.2 ⟨witness ja, hmem, hw_pred, hw_proj⟩
    · -- Step <3>1: case i ≠ k.
      exact ProjectSelectView.eval_congr (views i j) ((hI_ne hi).trans (hI'_ne hi).symm)
  -- Step <2>3: Q(I) ≠ Q(I').
  have hq_ne : q.eval I ≠ q.eval I' := by
    -- Step <3>1: t[U] ∈ Q(I').
    have hmem_I' : joinedSubtuple q.proj t ∈ q.eval I' := by
      refine PSJQuery.mem_eval_iff.2 ⟨t, fun i ↦ ?_, ht_pred, rfl⟩
      by_cases hi : i = k
      · subst hi
        rw [hI'_k]
        exact Set.mem_union_right _ (Set.mem_singleton _)
      · rw [hI'_ne hi]
        exact Set.mem_singleton _
    -- Step <3>2: t[U] ∉ Q(I).
    have hnot_mem_I : joinedSubtuple q.proj t ∉ q.eval I := by
      intro hs
      obtain ⟨s, hs_mem, hs_pred, hs_proj⟩ := PSJQuery.mem_eval_iff.1 hs
      have hsk : s k ∈ Ik := hI_k ▸ hs_mem k
      obtain ⟨ja, hja⟩ := hsk
      have hs_eq : s = Function.update t k (witness ja) := by
        funext i
        by_cases hi : i = k
        · subst hi
          simpa only [Function.update_self] using hja.symm
        · have hsi : s i ∈ ({t i} : Set (Tuple Cols D i)) := hI_ne hi ▸ hs_mem i
          rw [Set.mem_singleton_iff] at hsi
          simp only [Function.update_of_ne hi, hsi]
      apply hwitness_not_psi ja
      rw [psi_iff, ← hs_eq]
      exact ⟨hs_pred, hs_proj⟩
    intro heq
    exact hnot_mem_I (heq ▸ hmem_I')
  exact ⟨I, I', hI_fin, hI'_fin, hviews_eq, hq_ne⟩

/-- **Theorem 1 (part 1)** of `arXiv:2411.08874` (`\label{thm:determine}`): a set `views` of
project-select views determines a project-select-join query `q` without self-joins under
unrestricted set semantics if and only if condition `(⋆)` holds for every relation `i : Fin m`. -/
theorem determines_iff_forall_star {n : Fin m → ℕ}
    (views : ∀ i : Fin m, Fin (n i) → ProjectSelectView Cols D i)
    (q : PSJQuery Cols D) :
    Determines views q ↔ ∀ i : Fin m, starCondition views q i := by
  constructor
  · intro hdet i
    by_contra hnot
    obtain ⟨I, I', _, _, hviews, hq⟩ := exists_finite_counterexample_of_not_star hnot
    exact hq (determines_iff.1 hdet I I' hviews)
  · exact determines_of_forall_star

/-- Finite-determinacy characterization from Theorem 1: `views` determines `q` over finite
database instances if and only if condition `(⋆)` holds for every relation `i : Fin m`. -/
theorem finiteDetermines_iff_forall_star {n : Fin m → ℕ}
    (views : ∀ i : Fin m, Fin (n i) → ProjectSelectView Cols D i)
    (q : PSJQuery Cols D) :
    FiniteDetermines views q ↔ ∀ i : Fin m, starCondition views q i := by
  constructor
  · intro hdet i
    by_contra hnot
    obtain ⟨I, I', hIfin, hI'fin, hviews, hq⟩ := exists_finite_counterexample_of_not_star hnot
    exact hq (finiteDetermines_iff.1 hdet I I' hIfin hI'fin hviews)
  · intro hstar
    exact (determines_of_forall_star hstar).toFinite

/-- **Theorem 1 (part 2)** of `arXiv:2411.08874` (`\label{thm:determine}`, Appendix A Step `<1>3`):
for project-select views and a project-select-join query without self-joins, finite determinacy and
unrestricted determinacy coincide. -/
theorem finiteDetermines_iff_determines {n : Fin m → ℕ}
    (views : ∀ i : Fin m, Fin (n i) → ProjectSelectView Cols D i)
    (q : PSJQuery Cols D) :
    FiniteDetermines views q ↔ Determines views q :=
  (finiteDetermines_iff_forall_star views q).trans (determines_iff_forall_star views q).symm

end Papers.arxiv_2411_08874
