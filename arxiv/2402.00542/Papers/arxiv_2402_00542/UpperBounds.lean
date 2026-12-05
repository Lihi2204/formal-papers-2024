module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Alexis de Colnet, Friedrich
   Slivovsky, Stefan Szeider, "Hardness of Random Reordered Encodings of Parity for Resolution
   and CDCL", arXiv:2402.00542, https://arxiv.org/abs/2402.00542. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00542.AlignedResolution
public import Papers.arxiv_2402_00542.LowerBoundsRAddPar
public import Papers.arxiv_2402_00542.LowerBoundsRPar
public import Papers.arxiv_2402_00542.Reordering
public import Papers.arxiv_2402_00542.ReorderingER
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Upper Bounds for Reordered Parity (`rPar`) and Random Parity Addition (`rAddPar`)

This module completes Section *Sorting and Upper Bounds* (lines 1020–1177) of `arXiv:2402.00542v1`,
combining the `O(n log n)` DRAT⁻ and Extended Resolution reordering theorems (`Reordering.lean`,
`ReorderingER.lean`) with the `O(n)` aligned resolution refutations (`AlignedResolution.lean`):

* **Section "Sorting and Upper Bounds" Theorem 3** (`theorem_drat_rPar`): `O(n log n)` DRAT⁻
  refutations of `rPar(n, σ)` with zero new variables.
* **Section "Sorting and Upper Bounds" Theorem 4** (`er_rPar_noNewVars_disproof`,
  `theorem_er_rPar`, `main.tex:1035–1041`):
  - `er_rPar_noNewVars_disproof` disproves the literal claim of `O(n log n)` ER refutations
    *"with no new variables"* (since ER without new variables coincides with Resolution,
    contradicting Introduction Theorem 1).
  - `theorem_er_rPar` proves the repaired `O(n log n)` Extended Resolution upper bound allowing
    fresh extension variables.
* **Introduction Theorem 3 / Section "Sorting and Upper Bounds" Theorem 5**
  (`theorem_drat_rAddPar`, `theorem_drat_rAddParId`):
  `O(n log n)` DRAT⁻ refutations of `rAddPar(a, b, σ_c)` and `rAddPar(a, b)`.
* **Introduction Theorem 4 / Section "Sorting and Upper Bounds" Theorem 6**
  (`theorem_er_rAddPar`, `theorem_er_rAddParId`):
  `O(n log n)` Extended Resolution refutations of `rAddPar(a, b, σ_c)` and `rAddPar(a, b)`.
* **Concrete non-vacuity and paper-example witnesses**: matching Example 3 (`n = 5`),
  Example 4 (`n = 6`), the Dubois cyclic shift (`n = 4`), and explicit specializations of the
  headline lower- and upper-bound theorems.
-/

public section

namespace Papers.arxiv_2402_00542

open Cslib Cslib.Logic.PL Finset Filter Topology

/-! ### Headline Upper Bounds for `\rPar` and `\rAddPar` (DRAT⁻ & Extended Resolution) -/

section UpperBounds

private theorem isProof_of_forall_mem {V : Type*} [DecidableEq V] {φ : CNF V} :
    ∀ {ks : CNF V}, (∀ c ∈ ks, c ∈ φ) → φ.IsProof ks
  | [], _ => .nil
  | c :: _, h =>
    (isProof_of_forall_mem fun d hd => h d (List.mem_cons_of_mem _ hd)).mem
      (h c List.mem_cons_self)

/-- Helper: every variable occurring in a clause of `parityChain m X T` is either in `X` or `T`. -/
private theorem mem_vars_parityChain_or {V : Type*} {m : ℕ} {X : Fin m → Literal V}
    {T : Fin (m - 3) → V} {cl : Clause V} (hcl : cl ∈ parityChain m X T) {l : Literal V}
    (hl : l ∈ cl) : (∃ i : Fin m, l.1 = (X i).1) ∨ (∃ j : Fin (m - 3), l.1 = T j) := by
  have hxor3 : ∀ {a b c : Literal V}, cl ∈ xor3 a b c →
      l.1 = a.1 ∨ l.1 = b.1 ∨ l.1 = c.1 := fun hx => by
    obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp
  match m, X, T, hcl with
  | 0, _, _, hcl => simp [parityChain_zero] at hcl
  | 1, X, _, hcl =>
    simp only [parityChain_one, List.mem_singleton] at hcl
    subst hcl; simp only [List.mem_singleton] at hl; subst hl
    exact Or.inl ⟨0, by simp [Std.Sat.Literal.negate]⟩
  | 2, X, _, hcl =>
    simp only [parityChain_two, xor2_eq, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inl ⟨0, by simp [Std.Sat.Literal.negate]⟩
      · exact Or.inl ⟨1, by simp [Std.Sat.Literal.negate]⟩
  | 3, X, _, hcl =>
    rcases hxor3 hcl with h | h | h
    · exact Or.inl ⟨0, h⟩
    · exact Or.inl ⟨1, h⟩
    · exact Or.inl ⟨2, h⟩
  | k + 4, X, T, hcl =>
    simp only [parityChain_add_four, List.mem_append] at hcl
    rcases hcl with (hfirst | hmid) | hlast
    · rcases hxor3 hfirst with h | h | h
      · exact Or.inl ⟨0, h⟩
      · exact Or.inl ⟨1, h⟩
      · exact Or.inr ⟨⟨0, by omega⟩, h⟩
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hmid
      rcases hxor3 hj with h | h | h
      · exact Or.inr ⟨⟨j.val, by omega⟩, h⟩
      · exact Or.inl ⟨⟨j.val + 2, by omega⟩, h⟩
      · exact Or.inr ⟨⟨j.val + 1, by omega⟩, h⟩
    · rcases hxor3 hlast with h | h | h
      · exact Or.inr ⟨⟨k, by omega⟩, h⟩
      · exact Or.inl ⟨⟨k + 2, by omega⟩, h⟩
      · exact Or.inl ⟨⟨k + 3, by omega⟩, h⟩

/-- Helper: every input and Tseitin variable of a parity chain belongs to its `vars`. -/
private theorem vars_parityChain_contains {V : Type*} {m : ℕ} (X : Fin m → Literal V)
    (T : Fin (m - 3) → V) :
    (∀ i : Fin m, (X i).1 ∈ (parityChain m X T).vars) ∧
    (∀ j : Fin (m - 3), T j ∈ (parityChain m X T).vars) := by
  have hmem_xor3 : ∀ {a b c : Literal V} {φ : CNF V},
      (∀ cl ∈ xor3 a b c, cl ∈ φ) → a.1 ∈ φ.vars ∧ b.1 ∈ φ.vars ∧ c.1 ∈ φ.vars :=
    fun {a b c φ} h =>
      ⟨CNF.mem_vars.2 ⟨[a, b, c.negate], h _ (by simp [xor3_eq]), a.2, by simp⟩,
       CNF.mem_vars.2 ⟨[a, b, c.negate], h _ (by simp [xor3_eq]), b.2, by simp⟩,
       CNF.mem_vars.2 ⟨[a, b.negate, c], h _ (by simp [xor3_eq]), c.2, by simp⟩⟩
  match m with
  | 0 => exact ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  | 1 =>
    refine ⟨fun i => ?_, fun j => Fin.elim0 j⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact CNF.mem_vars.2 ⟨[(X 0).negate], by simp [parityChain_one], !(X 0).2,
      by simp [Std.Sat.Literal.negate]⟩
  | 2 =>
    refine ⟨fun i => ?_, fun j => Fin.elim0 j⟩
    fin_cases i
    · exact CNF.mem_vars.2 ⟨[X 0, (X 1).negate], by simp [parityChain_two, xor2_eq], (X 0).2,
        by simp⟩
    · exact CNF.mem_vars.2 ⟨[(X 0).negate, X 1], by simp [parityChain_two, xor2_eq], (X 1).2,
        by simp⟩
  | 3 =>
    have h3 := hmem_xor3 (a := X 0) (b := X 1) (c := X 2) (φ := parityChain 3 X T) (fun _ h => h)
    refine ⟨fun i => ?_, fun j => Fin.elim0 j⟩
    fin_cases i
    · exact h3.1
    · exact h3.2.1
    · exact h3.2.2
  | k + 4 =>
    have hfirst := hmem_xor3 (a := X 0) (b := X 1) (c := (T ⟨0, by omega⟩, true))
      (φ := parityChain (k + 4) X T)
      (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
    have hlast := hmem_xor3 (a := (T ⟨k, by omega⟩, true))
      (b := X ⟨k + 2, by omega⟩) (c := X ⟨k + 3, by omega⟩)
      (φ := parityChain (k + 4) X T) (fun _ h => List.mem_append_right _ h)
    have hmid : ∀ j : Fin k,
        T ⟨j.val, by omega⟩ ∈ (parityChain (k + 4) X T).vars ∧
        (X ⟨j.val + 2, by omega⟩).1 ∈ (parityChain (k + 4) X T).vars ∧
        T ⟨j.val + 1, by omega⟩ ∈ (parityChain (k + 4) X T).vars := fun j =>
      hmem_xor3 (a := (T ⟨j.val, by omega⟩, true)) (b := X ⟨j.val + 2, by omega⟩)
        (c := (T ⟨j.val + 1, by omega⟩, true)) (φ := parityChain (k + 4) X T)
        (fun _ h => List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.2 ⟨j, List.mem_finRange _, h⟩)))
    refine ⟨fun i => ?_, fun j => ?_⟩
    · by_cases h0 : i.val = 0
      · have hi : i = 0 := Fin.ext h0; rw [hi]; exact hfirst.1
      · by_cases h1 : i.val = 1
        · have hi : i = 1 := Fin.ext h1; rw [hi]; exact hfirst.2.1
        · by_cases h2 : i.val = k + 2
          · have hi : i = ⟨k + 2, by omega⟩ := Fin.ext h2; rw [hi]; exact hlast.2.1
          · by_cases h3 : i.val = k + 3
            · have hi : i = ⟨k + 3, by omega⟩ := Fin.ext h3; rw [hi]; exact hlast.2.2
            · have hi : i = ⟨i.val - 2 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi]; exact (hmid ⟨i.val - 2, by omega⟩).2.1
    · by_cases h0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h0; rw [hj]; exact hfirst.2.2
      · have hj : j = ⟨j.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj]; exact (hmid ⟨j.val - 1, by omega⟩).2.2

/-- **Theorem `\label{thm:DRATrpar}` (`main.tex:1021–1023`)**:
For every `n` and every permutation `σ ∈ Equiv.Perm (Fin n)`, `\rPar(n, \sigma)` admits a DRAT⁻
refutation (introducing zero new variables) of length `O(n log n)`. -/
theorem theorem_drat_rPar :
    ∃ C : ℕ, ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      DRATMinusRefutesInSize (rPar n σ) (C * n * (Nat.log 2 n + 1) + C) := by
  refine ⟨1024, fun n σ => ?_⟩
  cases n with
  | zero =>
    exact ⟨[[]], 0, Nat.zero_le _, .refl _, List.mem_cons_self⟩
  | succ k =>
    let φ := rPar (k + 1) σ
    let L := parity (k + 1) (rParX (k + 1)) RParVar.leftTseitin 1
    let R := parity (k + 1) (rParX' (k + 1)) RParVar.rightTseitin σ
    have hallow_L : ∀ cl ∈ L, ∀ l ∈ cl, l.1 ∈ φ.vars.toFinset := fun cl hcl l hl =>
      List.mem_toFinset.2 (CNF.mem_vars.2 ⟨cl, List.mem_append_left _ hcl, l.2, hl⟩)
    have hvarsR := vars_parityChain_contains (rParX' (k + 1) ∘ σ) RParVar.rightTseitin
    have hallow_X : ∀ i : Fin (k + 1), (rParX' (k + 1) i).1 ∈ φ.vars.toFinset := fun i =>
      List.mem_toFinset.2 (by
        have h := hvarsR.1 (σ.symm i)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
        obtain ⟨cl, hcl, b, hlb⟩ := CNF.mem_vars.1 h
        exact CNF.mem_vars.2 ⟨cl, List.mem_append_right _ hcl, b, hlb⟩)
    have hallow_T : ∀ j : Fin (k + 1 - 3), RParVar.rightTseitin j ∈ φ.vars.toFinset := fun j =>
      List.mem_toFinset.2 (by
        obtain ⟨cl, hcl, b, hlb⟩ := CNF.mem_vars.1 (hvarsR.2 j)
        exact CNF.mem_vars.2 ⟨cl, List.mem_append_right _ hcl, b, hlb⟩)
    have hX'_inj : Function.Injective fun i => (rParX' (k + 1) i).1 := fun i j h => by
      simp only [rParX'_apply, flipLastLit_fst, rParX_apply, RParVar.input.injEq] at h; exact h
    have hT_inj : Function.Injective (RParVar.rightTseitin (n := k + 1)) :=
      fun _ _ h => by simpa using h
    have hXT : ∀ i j, (rParX' (k + 1) i).1 ≠ RParVar.rightTseitin j := fun i j => by
      simp [rParX'_apply, flipLastLit_fst, rParX_apply]
    have hTL : ∀ j, ∀ cl ∈ L, ∀ l ∈ cl, l.1 ≠ RParVar.rightTseitin j := fun j cl hcl l hl => by
      rcases mem_vars_parityChain_or hcl hl with ⟨i, hi⟩ | ⟨j', hj'⟩
      · rw [hi]; simp [rParX_apply]
      · rw [hj']; simp
    obtain ⟨π_T, hreord⟩ := reordering_dratMinus (allowed := φ.vars.toFinset) (k + 1)
      (rParX' (k + 1)) RParVar.rightTseitin σ (Equiv.refl _) hX'_inj hT_inj hXT hTL
      hallow_X hallow_T hallow_L
    have hperm_in : List.Perm φ (R ++ L) := List.perm_append_comm
    have hperm_out : List.Perm (parity (k + 1) (rParX' (k + 1)) (RParVar.rightTseitin ∘ π_T)
        (Equiv.refl _) ++ L)
        (parityChain (k + 1) (fun i => (RParVar.input i, true)) RParVar.leftTseitin ++
          parityChainOdd (k + 1) (fun i => (RParVar.input i, true))
            (RParVar.rightTseitin ∘ π_T)) := by
      have hL_eq : L = parityChain (k + 1) (fun i => (RParVar.input i, true))
          RParVar.leftTseitin := rfl
      have hR_eq : parity (k + 1) (rParX' (k + 1)) (RParVar.rightTseitin ∘ π_T) (Equiv.refl _) =
          parityChainOdd (k + 1) (fun i => (RParVar.input i, true))
            (RParVar.rightTseitin ∘ π_T) := rfl
      rw [hL_eq, hR_eq]
      exact List.perm_append_comm
    have hder := (hreord.of_perm_left hperm_in).of_perm_right hperm_out
    have href := aligned_rPar_refutableInSize (n := k + 1) (by omega)
      RParVar.input RParVar.leftTseitin (RParVar.rightTseitin ∘ π_T)
      (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h)
      (hT_inj.comp π_T.injective) (fun _ _ => by simp) (fun _ _ => by simp)
    obtain ⟨ψ, m, hm, hd, hnil⟩ := dratMinusRefutesInSize_of_dratPerm_refutable hder href
    refine ⟨ψ, m, hm.trans ?_, hd, hnil⟩
    have hlog : 1 ≤ Nat.log 2 (k + 1) + 1 := Nat.succ_pos _
    nlinarith

/-- **Disproof of the literal no-new-variables clause in Section "Sorting and Upper Bounds"
Theorem 4 (`main.tex:1035–1037`)**:
Theorem 4 in Section *Sorting and Upper Bounds* (`main.tex:1035–1037`) literally states that
`rPar(n, σ)` has Extended Resolution refutations of size `O(n log n)` *"with no new
variables"*. Because Extended Resolution without new variables coincides with ordinary Resolution
(`erRefutesNoNewVarsInSize_iff_refutableInSize`), this literal phrasing contradicts Introduction
Theorem 1 (`theorem_hard_formulas`): for every constant `C : ℝ`, there exist `n ≥ 2` and
`σ ∈ Perm (Fin n)` such that `rPar(n, σ)` admits no no-new-variables ER refutation of size
`≤ C * n * log n`. -/
theorem er_rPar_noNewVars_disproof :
    ∀ C : ℝ, ∃ n ≥ 2, ∃ σ : Equiv.Perm (Fin n),
      ∀ s : ℕ, (s : ℝ) ≤ C * n * Real.log n → ¬ ERRefutesNoNewVarsInSize (rPar n σ) s := by
  intro C
  obtain ⟨α, hα, htend⟩ := theorem_hard_formulas
  have hev_prob : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) < probPerm n (fun σ =>
        ∀ s : ℕ, (rPar n σ).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s) :=
    htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hev_prob
  obtain ⟨N₀, hN₀⟩ := hev_prob
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < α * Real.log 2 := mul_pos hα hlog2
  have hc3 : 0 < (α * Real.log 2) ^ 3 := pow_pos hc 3
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (6 * max C 1 / (α * Real.log 2) ^ 3 + 2)
  let n : ℕ := max (max N₀ N₁) 2
  have hn2 : 2 ≤ n := le_max_right _ _
  have hnN0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnN1 : N₁ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hprob_pos : (0 : ℝ) < probPerm n (fun σ =>
      ∀ s : ℕ, (rPar n σ).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s) :=
    lt_trans (by norm_num) (hN₀ n hnN0)
  have hex_σ : ∃ σ : Equiv.Perm (Fin n),
      ∀ s : ℕ, (rPar n σ).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s := by
    classical
    by_contra hnone
    push Not at hnone
    have hzero : probPerm n (fun σ =>
        ∀ s : ℕ, (rPar n σ).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s) = 0 := by
      rw [probPerm_eq]
      have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          ∀ s : ℕ, (rPar n σ).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ _
        obtain ⟨s, hs, hlt⟩ := hnone σ
        exact fun h => not_lt.2 (h s hs) hlt
      simp [hfilt]
    linarith
  obtain ⟨σ, hσ⟩ := hex_σ
  refine ⟨n, hn2, σ, fun s hs hER => ?_⟩
  have hres : (rPar n σ).RefutableInSize s :=
    erRefutesNoNewVarsInSize_iff_refutableInSize.1 hER
  have hlb : (2 : ℝ) ^ (α * n) ≤ s := hσ s hres
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hC_le : C * (n : ℝ) * Real.log (n : ℝ) ≤ max C 1 * (n : ℝ) ^ 2 := by
    have h1 : C * (n : ℝ) * Real.log (n : ℝ) ≤ max C 1 * (n : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 1) hn_pos.le) hlog_nn
    have h2 : max C 1 * (n : ℝ) * Real.log (n : ℝ) ≤ max C 1 * (n : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (le_trans zero_le_one (le_max_right C 1))
        hn_pos.le)
    linarith [sq (n : ℝ)]
  have hexp_eq : (2 : ℝ) ^ (α * (n : ℝ)) = Real.exp (α * Real.log 2 * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hcube_le : (α * Real.log 2 * (n : ℝ)) ^ 3 / 6 ≤ Real.exp (α * Real.log 2 * (n : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := α * Real.log 2 * (n : ℝ))
      (mul_nonneg hc.le hn_pos.le) 4
    have h3 : (α * Real.log 2 * (n : ℝ)) ^ 3 / (Nat.factorial 3 : ℝ) ≤
        ∑ i ∈ Finset.range 4, (α * Real.log 2 * (n : ℝ)) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => (α * Real.log 2 * (n : ℝ)) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.2 (by decide))
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3] at h3
    exact h3.trans hsum
  have hn_gt : 6 * max C 1 / (α * Real.log 2) ^ 3 < (n : ℝ) := by
    have hN1_le : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN1
    linarith
  have hstrict : max C 1 * (n : ℝ) ^ 2 < (α * Real.log 2 * (n : ℝ)) ^ 3 / 6 := by
    have hmul : 6 * max C 1 < (α * Real.log 2) ^ 3 * (n : ℝ) := by
      have h := (div_lt_iff₀ hc3).1 hn_gt
      linarith
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hmul2 := mul_lt_mul_of_pos_right hmul hn2_pos
    linarith [show (α * Real.log 2 * (n : ℝ)) ^ 3 = (α * Real.log 2) ^ 3 * (n : ℝ) * (n : ℝ) ^ 2
      by ring]
  linarith

/-- **Repaired Section "Sorting and Upper Bounds" Theorem 4 for `rPar` (`main.tex:1035–1041`)**:
Allowing fresh extension variables (as used in Lemma 8), for every `n` and every
`σ ∈ Equiv.Perm (Fin n)`, `rPar(n, σ)` admits an Extended Resolution refutation of length
`O(n log n)`. -/
theorem theorem_er_rPar :
    ∃ C : ℕ, ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      ERRefutesInSize (rPar n σ) (C * n * (Nat.log 2 n + 1) + C) := by
  refine ⟨1024, fun n σ => ?_⟩
  cases n with
  | zero =>
    exact ⟨[[]], ERProof.mem .nil List.mem_cons_self, List.mem_cons_self, by simp⟩
  | succ k =>
    let φ := rPar (k + 1) σ
    let ls₀ : CNF (RParVar (k + 1) ⊕ ℕ) := φ.relabel Sum.inl
    have hp₀ : ERProof (φ.relabel Sum.inl) ls₀ :=
      ERProof.of_isProof (isProof_of_forall_mem fun _ h => h)
    have hfr₀ : FreshFrom ls₀ 0 := fun cl hcl l hl j _ => by
      obtain ⟨c₀, -, rfl⟩ := List.mem_map.1 hcl
      obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl
      intro h; cases h
    have hX'_inj : Function.Injective fun i => (rParX' (k + 1) i).1 := fun i j h => by
      simp only [rParX'_apply, flipLastLit_fst, rParX_apply, RParVar.input.injEq] at h; exact h
    have hT_inj : Function.Injective (RParVar.rightTseitin (n := k + 1)) :=
      fun _ _ h => by simpa using h
    have hXT : ∀ i j, (rParX' (k + 1) i).1 ≠ RParVar.rightTseitin j := fun i j => by
      simp [rParX'_apply, flipLastLit_fst, rParX_apply]
    have hcovR : ∀ cl ∈ (parity (k + 1) (rParX' (k + 1)) RParVar.rightTseitin σ).relabel Sum.inl,
        ∃ d ∈ ls₀, ClauseEquiv cl d := fun cl hcl => by
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hcl
      exact ⟨c₀.relabel Sum.inl, List.mem_map.2 ⟨c₀, List.mem_append_right _ hc₀, rfl⟩,
        ClauseEquiv.refl _⟩
    obtain ⟨T', ext, f', -, hp1, hlen1, -, hT'_inj, hT'_prov, hcovR'⟩ :=
      reordering_er hp₀ hfr₀ (k + 1) (rParX' (k + 1)) RParVar.rightTseitin σ (Equiv.refl _)
        hX'_inj hT_inj hXT hcovR
    let Xl : Fin (k + 1) → RParVar (k + 1) ⊕ ℕ := fun i => Sum.inl (RParVar.input i)
    let Sl : Fin (k + 1 - 3) → RParVar (k + 1) ⊕ ℕ := fun j => Sum.inl (RParVar.leftTseitin j)
    let ψ := parityChain (k + 1) (fun i => (Xl i, true)) Sl ++
      parityChainOdd (k + 1) (fun i => (Xl i, true)) T'
    have hcov_ψ : ∀ cl ∈ ψ, ∃ d ∈ ext ++ ls₀, ClauseEquiv cl d := by
      intro cl hcl
      rcases List.mem_append.1 hcl with hL | hR
      · have hL' : cl ∈ (parity (k + 1) (rParX (k + 1)) RParVar.leftTseitin 1).relabel Sum.inl := by
          rw [parity_eq, relabel_parityChain]
          have hfun : (fun i : Fin (k + 1) =>
              (Sum.inl ((rParX (k + 1) ∘ (1 : Equiv.Perm (Fin (k + 1)))) i).1,
                ((rParX (k + 1) ∘ (1 : Equiv.Perm (Fin (k + 1)))) i).2)) =
              fun i => (Xl i, true) := funext fun i => by simp [rParX_apply, Xl]
          simpa only [hfun, Sl] using hL
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hL'
        exact ⟨c₀.relabel Sum.inl,
          List.mem_append_right _ (List.mem_map.2 ⟨c₀, List.mem_append_left _ hc₀, rfl⟩),
          ClauseEquiv.refl _⟩
      · have hR' : cl ∈ parity (k + 1)
            (fun i => (Sum.inl (rParX' (k + 1) i).1, (rParX' (k + 1) i).2)) T' (Equiv.refl _) := by
          have heq : parityChainOdd (k + 1) (fun i => (Xl i, true)) T' =
              parity (k + 1) (fun i => (Sum.inl (rParX' (k + 1) i).1, (rParX' (k + 1) i).2))
                T' (Equiv.refl _) := by
            rw [parity_eq, parityChainOdd_eq_flipLastLit (Nat.succ_pos k)]
            congr 1; funext i
            simp only [Function.comp_apply, Equiv.refl_apply, rParX'_apply, flipLastLit_succ,
              rParX_apply, Xl]
            by_cases hi : i = Fin.last k <;> simp [hi, Std.Sat.Literal.negate]
          rwa [heq] at hR
        exact hcovR' cl hR'
    have hXT' : ∀ i j, Xl i ≠ T' j := fun i j => by
      rcases hT'_prov j with ⟨j₀, hj⟩ | ⟨r, -, -, hj⟩ <;> (rw [hj]; simp [Xl])
    have href := aligned_rPar_refutableInSize (n := k + 1) (by omega) Xl Sl T'
      (fun _ _ h => by simpa [Xl] using h) (fun _ _ h => by simpa [Sl] using h) hT'_inj
      (fun _ _ => by simp [Xl, Sl]) hXT'
    obtain ⟨ls, hp_fin, hnil, hlen_fin⟩ := erRefutesInSize_of_covered_refutable hp1 href hcov_ψ
    have hls0_len : ls₀.length ≤ 8 * (k + 1) + 8 := by
      dsimp only [ls₀, φ, CNF.relabel]
      rw [rPar_succ, parity_eq, parity_eq, List.length_map, List.length_append]
      have h1 := length_parityChain_le (k + 1) (rParX (k + 1) ∘ (1 : Equiv.Perm (Fin (k + 1))))
        RParVar.leftTseitin
      have h2 := length_parityChain_le (k + 1) (rParX' (k + 1) ∘ σ) RParVar.rightTseitin
      omega
    refine ⟨ls, hp_fin, hnil, hlen_fin.trans ?_⟩
    rw [List.length_append]
    have hlog : 1 ≤ Nat.log 2 (k + 1) + 1 := Nat.succ_pos _
    nlinarith

private theorem parityChainOdd_eq_nil_of_zero {V : Type*} {m : ℕ} (hm : m = 0)
    (X : Fin m → Literal V) (T : Fin (m - 3) → V) : parityChainOdd m X T = [[]] := by
  subst hm; rfl

/-- Helper identifying the third (odd-parity) chain of `\rAddPar` with a permuted `flipOptLit`
chain. -/
private theorem rAddPar_oddChain_eq {n : ℕ} (A B : Finset (Fin n))
    (hC_pos : 1 ≤ #(symmDiff A B)) (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B)) :
    let C := symmDiff A B
    let π_c : Equiv.Perm (Fin #C) := σ_c.trans (incOrder C).symm
    let k₀ : Fin #C := π_c ⟨#C - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hC_pos)
      Nat.zero_lt_one⟩
    let XC_lit : Fin #C → Literal (RAddParVar n A B) :=
      flipOptLit #C (some k₀) fun k => RAddParVar.input (incOrder C k).1
    parityChainOdd #C (fun k => (RAddParVar.input (σ_c k).1, true)) RAddParVar.tseitinC =
      parity #C XC_lit RAddParVar.tseitinC π_c := by
  intro C π_c k₀ XC_lit
  rw [parityChainOdd_eq_flipLastLit hC_pos, parity_eq]; congr 1; funext k
  apply Prod.ext
  · simp only [Function.comp_apply, XC_lit, flipOptLit_fst, flipLastLit_fst]
    exact congrArg RAddParVar.input (by simp [π_c])
  · simp only [Function.comp_apply, XC_lit, flipOptLit_snd, flipLastLit_snd]
    by_cases hk : k.val = #(symmDiff A B) - 1
    · have hkeq : k = ⟨#(symmDiff A B) - 1, by omega⟩ := Fin.ext hk
      rw [hkeq]; simp [k₀, C]
    · have hne : some k₀ ≠ some (π_c k) := fun h => hk (by
        have := π_c.injective (Option.some.inj h).symm
        exact congrArg Fin.val this)
      simp [hk, hne]

/-- **Theorem `\label{thm:threedrat}` (`main.tex:1044–1046`, arbitrary `σ_c`)**:
For every `n`, every `A, B ⊆ Fin n`, and every ordering `σ_a, σ_b, σ_c`, `\rAddPar(a, b, \sigma_c)`
admits a DRAT⁻ refutation (zero new variables) of length `O(n log n)`. -/
theorem theorem_drat_rAddPar :
    ∃ C : ℕ, ∀ (n : ℕ) (A B : Finset (Fin n))
      (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B)
      (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B)),
      DRATMinusRefutesInSize (rAddPar A B σ_a σ_b σ_c) (C * n * (Nat.log 2 n + 1) + C) := by
  refine ⟨4096, fun n A B σ_a σ_b σ_c => ?_⟩
  let C := symmDiff A B
  by_cases hC0 : #C = 0
  · refine ⟨rAddPar A B σ_a σ_b σ_c, 0, Nat.zero_le _, .refl _, ?_⟩
    apply List.mem_append_right
    rw [parityChainOdd_eq_nil_of_zero hC0]
    exact List.mem_cons_self
  · have hC_pos : 1 ≤ #C := by omega
    let φ := rAddPar A B σ_a σ_b σ_c
    let allowed := φ.vars.toFinset
    let XA : Fin #A → Literal (RAddParVar n A B) :=
      fun k => (RAddParVar.input (incOrder A k).1, true)
    let XB : Fin #B → Literal (RAddParVar n A B) :=
      fun k => (RAddParVar.input (incOrder B k).1, true)
    let π_a : Equiv.Perm (Fin #A) := σ_a.trans (incOrder A).symm
    let π_b : Equiv.Perm (Fin #B) := σ_b.trans (incOrder B).symm
    let π_c : Equiv.Perm (Fin #C) := σ_c.trans (incOrder C).symm
    let k₀ : Fin #C := π_c ⟨#C - 1, by omega⟩
    let XC_lit : Fin #C → Literal (RAddParVar n A B) :=
      flipOptLit #C (some k₀) fun k => RAddParVar.input (incOrder C k).1
    have hA_eq : parityChain #A (fun k => (RAddParVar.input (σ_a k).1, true)) RAddParVar.tseitinA =
        parity #A XA RAddParVar.tseitinA π_a := by
      rw [parity_eq]; congr 1; funext k; simp [XA, π_a]
    have hB_eq : parityChain #B (fun k => (RAddParVar.input (σ_b k).1, true)) RAddParVar.tseitinB =
        parity #B XB RAddParVar.tseitinB π_b := by
      rw [parity_eq]; congr 1; funext k; simp [XB, π_b]
    have hC_eq : parityChainOdd #C (fun k => (RAddParVar.input (σ_c k).1, true))
        RAddParVar.tseitinC = parity #C XC_lit RAddParVar.tseitinC π_c :=
      rAddPar_oddChain_eq A B hC_pos σ_c
    let A0 := parity #A XA RAddParVar.tseitinA π_a
    let B0 := parity #B XB RAddParVar.tseitinB π_b
    let C0 := parity #C XC_lit RAddParVar.tseitinC π_c
    have hφ_eq : φ = A0 ++ B0 ++ C0 := by
      dsimp only [φ, A0, B0, C0]; rw [rAddPar_eq, hA_eq, hB_eq, hC_eq]
    have hallow_φ : ∀ cl ∈ A0 ++ B0 ++ C0, ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl =>
      List.mem_toFinset.2 (CNF.mem_vars.2 ⟨cl, by rwa [hφ_eq], l.2, hl⟩)
    have hvarsA := vars_parityChain_contains (XA ∘ π_a) RAddParVar.tseitinA
    have hvarsB := vars_parityChain_contains (XB ∘ π_b) RAddParVar.tseitinB
    have hvarsC := vars_parityChain_contains (XC_lit ∘ π_c) RAddParVar.tseitinC
    have hallow_XA : ∀ i, (XA i).1 ∈ allowed := fun i => List.mem_toFinset.2 (by
      have h := hvarsA.1 (π_a.symm i); simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
      obtain ⟨cl, hcl, b, hlb⟩ := CNF.mem_vars.1 h
      exact CNF.mem_vars.2 ⟨cl,
        (by rw [hφ_eq]; exact List.mem_append_left _ (List.mem_append_left _ hcl)), b, hlb⟩)
    have hallow_TA : ∀ j, RAddParVar.tseitinA j ∈ allowed := fun j => List.mem_toFinset.2 (by
      obtain ⟨cl, hcl, b, hlb⟩ := CNF.mem_vars.1 (hvarsA.2 j)
      exact CNF.mem_vars.2 ⟨cl,
        (by rw [hφ_eq]; exact List.mem_append_left _ (List.mem_append_left _ hcl)), b, hlb⟩)
    have hallow_XB : ∀ i, (XB i).1 ∈ allowed := fun i => List.mem_toFinset.2 (by
      have h := hvarsB.1 (π_b.symm i); simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
      obtain ⟨cl, hcl, b, hlb⟩ := CNF.mem_vars.1 h
      exact CNF.mem_vars.2 ⟨cl,
        (by rw [hφ_eq]; exact List.mem_append_left _ (List.mem_append_right _ hcl)), b, hlb⟩)
    have hallow_TB : ∀ j, RAddParVar.tseitinB j ∈ allowed := fun j => List.mem_toFinset.2 (by
      obtain ⟨cl, hcl, b, hlb⟩ := CNF.mem_vars.1 (hvarsB.2 j)
      exact CNF.mem_vars.2 ⟨cl,
        (by rw [hφ_eq]; exact List.mem_append_left _ (List.mem_append_right _ hcl)), b, hlb⟩)
    have hallow_XC : ∀ i, (XC_lit i).1 ∈ allowed := fun i => List.mem_toFinset.2 (by
      have h := hvarsC.1 (π_c.symm i); simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
      obtain ⟨cl, hcl, b, hlb⟩ := CNF.mem_vars.1 h
      exact CNF.mem_vars.2 ⟨cl, (by rw [hφ_eq]; exact List.mem_append_right _ hcl), b, hlb⟩)
    have hallow_TC : ∀ j, RAddParVar.tseitinC j ∈ allowed := fun j => List.mem_toFinset.2 (by
      obtain ⟨cl, hcl, b, hlb⟩ := CNF.mem_vars.1 (hvarsC.2 j)
      exact CNF.mem_vars.2 ⟨cl, (by rw [hφ_eq]; exact List.mem_append_right _ hcl), b, hlb⟩)
    obtain ⟨ρ_a, hdA⟩ := reordering_dratMinus (allowed := allowed) #A XA RAddParVar.tseitinA
      π_a (Equiv.refl _) (F := B0 ++ C0)
      (fun i j h => (incOrder A).injective (Subtype.ext (by simpa [XA] using h)))
      (fun _ _ h => by simpa using h) (fun _ _ => by simp [XA])
      (fun j cl hcl l hl => by
        rcases List.mem_append.1 hcl with hB | hC
        · rcases mem_vars_parityChain_or hB hl with ⟨i, hi⟩ | ⟨j', hj'⟩
          · rw [hi]; simp [XB]
          · rw [hj']; simp
        · rcases mem_vars_parityChain_or hC hl with ⟨i, hi⟩ | ⟨j', hj'⟩
          · rw [hi]; simp [XC_lit]
          · rw [hj']; simp)
      hallow_XA hallow_TA (fun cl hcl l hl => hallow_φ cl (by
        rcases List.mem_append.1 hcl with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_right _ h1)
        · exact List.mem_append_right _ h2) l hl)
    let A1 := parity #A XA (RAddParVar.tseitinA ∘ ρ_a) (Equiv.refl _)
    have hallow_A1 : ∀ cl ∈ A1, ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl => by
      rcases mem_vars_parityChain_or hcl hl with ⟨i, hi⟩ | ⟨j, hj⟩
      · rw [hi]; exact hallow_XA _
      · rw [hj]; exact hallow_TA _
    obtain ⟨ρ_b, hdB⟩ := reordering_dratMinus (allowed := allowed) #B XB RAddParVar.tseitinB
      π_b (Equiv.refl _) (F := A1 ++ C0)
      (fun i j h => (incOrder B).injective (Subtype.ext (by simpa [XB] using h)))
      (fun _ _ h => by simpa using h) (fun _ _ => by simp [XB])
      (fun j cl hcl l hl => by
        rcases List.mem_append.1 hcl with hA | hC
        · rcases mem_vars_parityChain_or hA hl with ⟨i, hi⟩ | ⟨j', hj'⟩
          · rw [hi]; simp [XA]
          · rw [hj']; simp
        · rcases mem_vars_parityChain_or hC hl with ⟨i, hi⟩ | ⟨j', hj'⟩
          · rw [hi]; simp [XC_lit]
          · rw [hj']; simp)
      hallow_XB hallow_TB (fun cl hcl l hl => by
        rcases List.mem_append.1 hcl with h1 | h2
        · exact hallow_A1 cl h1 l hl
        · exact hallow_φ cl (List.mem_append_right _ h2) l hl)
    let B1 := parity #B XB (RAddParVar.tseitinB ∘ ρ_b) (Equiv.refl _)
    have hallow_B1 : ∀ cl ∈ B1, ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl => by
      rcases mem_vars_parityChain_or hcl hl with ⟨i, hi⟩ | ⟨j, hj⟩
      · rw [hi]; exact hallow_XB _
      · rw [hj]; exact hallow_TB _
    obtain ⟨ρ_c, hdC⟩ := reordering_dratMinus (allowed := allowed) #C XC_lit RAddParVar.tseitinC
      π_c (Equiv.refl _) (F := A1 ++ B1)
      (fun i j h => (incOrder C).injective (Subtype.ext (by simpa [XC_lit] using h)))
      (fun _ _ h => by simpa using h) (fun _ _ => by simp [XC_lit])
      (fun j cl hcl l hl => by
        rcases List.mem_append.1 hcl with hA | hB
        · rcases mem_vars_parityChain_or hA hl with ⟨i, hi⟩ | ⟨j', hj'⟩
          · rw [hi]; simp [XA]
          · rw [hj']; simp
        · rcases mem_vars_parityChain_or hB hl with ⟨i, hi⟩ | ⟨j', hj'⟩
          · rw [hi]; simp [XB]
          · rw [hj']; simp)
      hallow_XC hallow_TC (fun cl hcl l hl => by
        rcases List.mem_append.1 hcl with h1 | h2
        · exact hallow_A1 cl h1 l hl
        · exact hallow_B1 cl h2 l hl)
    let C1 := parity #C XC_lit (RAddParVar.tseitinC ∘ ρ_c) (Equiv.refl _)
    have hp01 : List.Perm φ (A0 ++ (B0 ++ C0)) := by rw [hφ_eq, List.append_assoc]
    have hp12 : List.Perm (A1 ++ (B0 ++ C0)) (B0 ++ (A1 ++ C0)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right C0
    have hp23 : List.Perm (B1 ++ (A1 ++ C0)) (C0 ++ (A1 ++ B1)) := by
      have h1 : List.Perm (B1 ++ (A1 ++ C0)) ((A1 ++ B1) ++ C0) := by
        rw [← List.append_assoc]; exact List.perm_append_comm.append_right C0
      exact h1.trans List.perm_append_comm
    have hp34 : List.Perm (C1 ++ (A1 ++ B1)) (A1 ++ B1 ++ C1) := List.perm_append_comm
    have hder_all := (((hdA.of_perm_left hp01).trans (hdB.of_perm_left hp12)).trans
      (hdC.of_perm_left hp23)).of_perm_right hp34
    have href := aligned_rAddPar_refutableInSize A B k₀ RAddParVar.input
      (RAddParVar.tseitinA ∘ ρ_a) (RAddParVar.tseitinB ∘ ρ_b) (RAddParVar.tseitinC ∘ ρ_c)
      (fun _ _ h => by simpa using h)
      (Function.Injective.comp (fun _ _ h => by simpa using h) ρ_a.injective)
      (Function.Injective.comp (fun _ _ h => by simpa using h) ρ_b.injective)
      (Function.Injective.comp (fun _ _ h => by simpa using h) ρ_c.injective)
      (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
    obtain ⟨ψ, m, hm, hd, hnil⟩ := dratMinusRefutesInSize_of_dratPerm_refutable hder_all href
    refine ⟨ψ, m, hm.trans ?_, hd, hnil⟩
    have hA_le : #A ≤ n := by simpa using Finset.card_le_univ A
    have hB_le : #B ≤ n := by simpa using Finset.card_le_univ B
    have hC_le : #C ≤ n := by simpa using Finset.card_le_univ C
    have hlogA : Nat.log 2 #A ≤ Nat.log 2 n := Nat.log_mono_right hA_le
    have hlogB : Nat.log 2 #B ≤ Nat.log 2 n := Nat.log_mono_right hB_le
    have hlogC : Nat.log 2 #C ≤ Nat.log 2 n := Nat.log_mono_right hC_le
    have hlog_pos : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
    have h1 : 300 * #A * (Nat.log 2 #A + 1) ≤ 300 * n * (Nat.log 2 n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 300 hA_le) (Nat.add_le_add_right hlogA 1)
    have h2 : 300 * #B * (Nat.log 2 #B + 1) ≤ 300 * n * (Nat.log 2 n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 300 hB_le) (Nat.add_le_add_right hlogB 1)
    have h3 : 300 * #C * (Nat.log 2 #C + 1) ≤ 300 * n * (Nat.log 2 n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 300 hC_le) (Nat.add_le_add_right hlogC 1)
    nlinarith

/-- **Theorem `\label{thm:threedrat}` (`main.tex:1044–1046`, canonical `\rAddPar(a, b)`)**:
Every `\rAddPar(a, b)` formula admits an `O(n log n)` DRAT⁻ refutation. -/
theorem theorem_drat_rAddParId :
    ∃ C : ℕ, ∀ (n : ℕ) (A B : Finset (Fin n)) (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B),
      DRATMinusRefutesInSize (rAddParId A B σ_a σ_b) (C * n * (Nat.log 2 n + 1) + C) := by
  obtain ⟨C, hC⟩ := theorem_drat_rAddPar
  exact ⟨C, fun n A B σ_a σ_b => hC n A B σ_a σ_b (idOrder (symmDiff A B))⟩

/-- **Theorem `\label{thm:threeER}` (`main.tex:1170–1172`, arbitrary `σ_c`)**:
For every `n`, every `A, B ⊆ Fin n`, and every ordering `σ_a, σ_b, σ_c`, `\rAddPar(a, b, \sigma_c)`
admits an Extended Resolution refutation of length `O(n log n)`. -/
theorem theorem_er_rAddPar :
    ∃ C : ℕ, ∀ (n : ℕ) (A B : Finset (Fin n))
      (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B)
      (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B)),
      ERRefutesInSize (rAddPar A B σ_a σ_b σ_c) (C * n * (Nat.log 2 n + 1) + C) := by
  refine ⟨4096, fun n A B σ_a σ_b σ_c => ?_⟩
  let C := symmDiff A B
  by_cases hC0 : #C = 0
  · refine ⟨[[]], ERProof.mem .nil ?_, List.mem_cons_self, by simp⟩
    refine List.mem_map.2 ⟨[], List.mem_append_right _ ?_, rfl⟩
    rw [parityChainOdd_eq_nil_of_zero hC0]
    exact List.mem_cons_self
  · have hC_pos : 1 ≤ #C := by omega
    let φ := rAddPar A B σ_a σ_b σ_c
    let ls₀ : CNF (RAddParVar n A B ⊕ ℕ) := φ.relabel Sum.inl
    have hp₀ : ERProof (φ.relabel Sum.inl) ls₀ :=
      ERProof.of_isProof (isProof_of_forall_mem fun _ h => h)
    have hfr₀ : FreshFrom ls₀ 0 := fun cl hcl l hl j _ => by
      obtain ⟨c₀, -, rfl⟩ := List.mem_map.1 hcl
      obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl
      intro h; cases h
    let XA : Fin #A → Literal (RAddParVar n A B) :=
      fun k => (RAddParVar.input (incOrder A k).1, true)
    let XB : Fin #B → Literal (RAddParVar n A B) :=
      fun k => (RAddParVar.input (incOrder B k).1, true)
    let π_a : Equiv.Perm (Fin #A) := σ_a.trans (incOrder A).symm
    let π_b : Equiv.Perm (Fin #B) := σ_b.trans (incOrder B).symm
    let π_c : Equiv.Perm (Fin #C) := σ_c.trans (incOrder C).symm
    let k₀ : Fin #C := π_c ⟨#C - 1, by omega⟩
    let XC_lit : Fin #C → Literal (RAddParVar n A B) :=
      flipOptLit #C (some k₀) fun k => RAddParVar.input (incOrder C k).1
    have hA_eq : parityChain #A (fun k => (RAddParVar.input (σ_a k).1, true)) RAddParVar.tseitinA =
        parity #A XA RAddParVar.tseitinA π_a := by
      rw [parity_eq]; congr 1; funext k; simp [XA, π_a]
    have hB_eq : parityChain #B (fun k => (RAddParVar.input (σ_b k).1, true)) RAddParVar.tseitinB =
        parity #B XB RAddParVar.tseitinB π_b := by
      rw [parity_eq]; congr 1; funext k; simp [XB, π_b]
    have hC_eq : parityChainOdd #C (fun k => (RAddParVar.input (σ_c k).1, true))
        RAddParVar.tseitinC = parity #C XC_lit RAddParVar.tseitinC π_c :=
      rAddPar_oddChain_eq A B hC_pos σ_c
    obtain ⟨Ta', ext1, f1, -, hp1, hlen1, hfr1, hTa'_inj, hTa'_prov, hcovA'⟩ :=
      reordering_er hp₀ hfr₀ #A XA RAddParVar.tseitinA π_a (Equiv.refl _)
        (fun i j h => (incOrder A).injective (Subtype.ext (by simpa [XA] using h)))
        (fun _ _ h => by simpa using h) (fun _ _ => by simp [XA])
        (fun cl hcl => by
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hcl
          exact ⟨c₀.relabel Sum.inl, List.mem_map.2 ⟨c₀,
            List.mem_append_left _ (List.mem_append_left _ (by rwa [hA_eq])), rfl⟩,
            ClauseEquiv.refl _⟩)
    obtain ⟨Tb', ext2, f2, -, hp2, hlen2, hfr2, hTb'_inj, hTb'_prov, hcovB'⟩ :=
      reordering_er hp1 hfr1 #B XB RAddParVar.tseitinB π_b (Equiv.refl _)
        (fun i j h => (incOrder B).injective (Subtype.ext (by simpa [XB] using h)))
        (fun _ _ h => by simpa using h) (fun _ _ => by simp [XB])
        (fun cl hcl => by
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hcl
          exact ⟨c₀.relabel Sum.inl, List.mem_append_right _ (List.mem_map.2 ⟨c₀,
            List.mem_append_left _ (List.mem_append_right _ (by rwa [hB_eq])), rfl⟩),
            ClauseEquiv.refl _⟩)
    obtain ⟨Tc', ext3, f3, -, hp3, hlen3, -, hTc'_inj, hTc'_prov, hcovC'⟩ :=
      reordering_er hp2 hfr2 #C XC_lit RAddParVar.tseitinC π_c (Equiv.refl _)
        (fun i j h => (incOrder C).injective (Subtype.ext (by simpa [XC_lit] using h)))
        (fun _ _ h => by simpa using h) (fun _ _ => by simp [XC_lit])
        (fun cl hcl => by
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hcl
          exact ⟨c₀.relabel Sum.inl, List.mem_append_right _ (List.mem_append_right _
            (List.mem_map.2 ⟨c₀, List.mem_append_right _ (by rwa [hC_eq]), rfl⟩)),
            ClauseEquiv.refl _⟩)
    let Xl : Fin n → RAddParVar n A B ⊕ ℕ := fun i => Sum.inl (RAddParVar.input i)
    have hXTa' : ∀ i j, Xl i ≠ Ta' j := fun i j => by
      rcases hTa'_prov j with ⟨j₀, hj⟩ | ⟨r, -, -, hj⟩ <;> (rw [hj]; simp [Xl])
    have hXTb' : ∀ i j, Xl i ≠ Tb' j := fun i j => by
      rcases hTb'_prov j with ⟨j₀, hj⟩ | ⟨r, -, -, hj⟩ <;> (rw [hj]; simp [Xl])
    have hXTc' : ∀ i j, Xl i ≠ Tc' j := fun i j => by
      rcases hTc'_prov j with ⟨j₀, hj⟩ | ⟨r, -, -, hj⟩ <;> (rw [hj]; simp [Xl])
    have href := aligned_rAddPar_refutableInSize A B k₀ Xl Ta' Tb' Tc'
      (fun _ _ h => by simpa [Xl] using h) hTa'_inj hTb'_inj hTc'_inj hXTa' hXTb' hXTc'
    have hcov_all : ∀ cl ∈
        parityChain #A (fun k => (Xl (incOrder A k).1, true)) Ta' ++
        parityChain #B (fun k => (Xl (incOrder B k).1, true)) Tb' ++
        parityChain #C (flipOptLit #C (some k₀) fun k => Xl (incOrder C k).1) Tc',
        ∃ d ∈ ext3 ++ (ext2 ++ (ext1 ++ ls₀)), ClauseEquiv cl d := by
      intro cl hcl
      rcases List.mem_append.1 hcl with hAB | hC
      · rcases List.mem_append.1 hAB with hA | hB
        · obtain ⟨d, hd, heq⟩ := hcovA' cl hA
          exact ⟨d, List.mem_append_right _ (List.mem_append_right _ hd), heq⟩
        · obtain ⟨d, hd, heq⟩ := hcovB' cl hB
          exact ⟨d, List.mem_append_right _ hd, heq⟩
      · exact hcovC' cl hC
    obtain ⟨ls, hp_fin, hnil, hlen_fin⟩ := erRefutesInSize_of_covered_refutable hp3 href hcov_all
    have hA_le : #A ≤ n := by simpa using Finset.card_le_univ A
    have hB_le : #B ≤ n := by simpa using Finset.card_le_univ B
    have hC_le : #C ≤ n := by simpa using Finset.card_le_univ C
    have hls0_len : ls₀.length ≤ 12 * n + 12 := by
      dsimp only [ls₀, φ, CNF.relabel]
      rw [rAddPar_eq, List.length_map, List.length_append, List.length_append, hA_eq, hB_eq, hC_eq,
        parity_eq, parity_eq, parity_eq]
      have h1 := length_parityChain_le #A (XA ∘ π_a) RAddParVar.tseitinA
      have h2 := length_parityChain_le #B (XB ∘ π_b) RAddParVar.tseitinB
      have h3 := length_parityChain_le #C (XC_lit ∘ π_c) RAddParVar.tseitinC
      omega
    refine ⟨ls, hp_fin, hnil, hlen_fin.trans ?_⟩
    simp only [List.length_append]
    have hlogA : Nat.log 2 #A ≤ Nat.log 2 n := Nat.log_mono_right hA_le
    have hlogB : Nat.log 2 #B ≤ Nat.log 2 n := Nat.log_mono_right hB_le
    have hlogC : Nat.log 2 #C ≤ Nat.log 2 n := Nat.log_mono_right hC_le
    have hlog_pos : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
    have h1 : 400 * #A * (Nat.log 2 #A + 1) ≤ 400 * n * (Nat.log 2 n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 400 hA_le) (Nat.add_le_add_right hlogA 1)
    have h2 : 400 * #B * (Nat.log 2 #B + 1) ≤ 400 * n * (Nat.log 2 n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 400 hB_le) (Nat.add_le_add_right hlogB 1)
    have h3 : 400 * #C * (Nat.log 2 #C + 1) ≤ 400 * n * (Nat.log 2 n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 400 hC_le) (Nat.add_le_add_right hlogC 1)
    nlinarith

/-- **Theorem `\label{thm:threeER}` (`main.tex:1170–1172`, canonical `\rAddPar(a, b)`)**:
Every `\rAddPar(a, b)` formula admits an `O(n log n)` Extended Resolution refutation. -/
theorem theorem_er_rAddParId :
    ∃ C : ℕ, ∀ (n : ℕ) (A B : Finset (Fin n)) (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B),
      ERRefutesInSize (rAddParId A B σ_a σ_b) (C * n * (Nat.log 2 n + 1) + C) := by
  obtain ⟨C, hC⟩ := theorem_er_rAddPar
  exact ⟨C, fun n A B σ_a σ_b => hC n A B σ_a σ_b (idOrder (symmDiff A B))⟩

end UpperBounds

/-! ### Concrete Non-Vacuity & Paper-Example Witnesses -/

section ConcreteWitnesses

/-- The 0-indexed permutation `σ = (2, 0, 4, 3, 1)` on `Fin 5` corresponding to Example
`\label{example:G_sigma}` (`main.tex:565–644`, where 1-indexed `σ(1)=3, σ(2)=1, σ(3)=5, σ(4)=4,
σ(5)=2`). -/
def exampleGSigmaPerm : Equiv.Perm (Fin 5) where
  toFun
    | 0 => 2
    | 1 => 0
    | 2 => 4
    | 3 => 3
    | 4 => 1
  invFun
    | 0 => 1
    | 1 => 4
    | 2 => 0
    | 3 => 3
    | 4 => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- **Concrete witness for Example `\label{example:G_sigma}` (`main.tex:565–644`)**:
for `n = 5` and `σ = exampleGSigmaPerm`, `G^*_σ` contains the edges `{0,2}, {0,4}, {1,3}, {3,4}`
depicted in the figure, `\rPar(5, \sigma)` is a connected 3-regular unsatisfiable Tseitin formula,
and admits both DRAT⁻ and Extended Resolution refutations. -/
theorem example_G_sigma_witness :
    (graphGStar 5 exampleGSigmaPerm).Adj 0 2 ∧
    (graphGStar 5 exampleGSigmaPerm).Adj 0 4 ∧
    (graphGStar 5 exampleGSigmaPerm).Adj 1 3 ∧
    (graphGStar 5 exampleGSigmaPerm).Adj 3 4 ∧
    ¬ (rPar 5 exampleGSigmaPerm).Satisfiable ∧
    (Multigraph.toSimpleGraph (rParEnds 5 (by omega) exampleGSigmaPerm)).Connected ∧
    (∃ k, DRATMinusRefutesInSize (rPar 5 exampleGSigmaPerm) k) ∧
    (∃ s, ERRefutesInSize (rPar 5 exampleGSigmaPerm) s) := by
  have h02 : (graphGStar 5 exampleGSigmaPerm).Adj 0 2 :=
    graphGStar_adj_iff.2 (Or.inr (pathAdj_iff.2 (Or.inr rfl)))
  have h04 : (graphGStar 5 exampleGSigmaPerm).Adj 0 4 :=
    graphGStar_adj_iff.2 (Or.inr (pathAdj_iff.2 (Or.inl rfl)))
  have h13 : (graphGStar 5 exampleGSigmaPerm).Adj 1 3 :=
    graphGStar_adj_iff.2 (Or.inr (pathAdj_iff.2 (Or.inr rfl)))
  have h34 : (graphGStar 5 exampleGSigmaPerm).Adj 3 4 :=
    graphGStar_adj_iff.2 (Or.inl (pathAdj_iff.2 (Or.inl rfl)))
  obtain ⟨C1, hD⟩ := theorem_drat_rPar
  obtain ⟨C2, hE⟩ := theorem_er_rPar
  exact ⟨h02, h04, h13, h34, rPar_not_satisfiable 5 exampleGSigmaPerm,
    rParEnds_connected 5 (by omega) exampleGSigmaPerm,
    ⟨_, hD 5 exampleGSigmaPerm⟩, ⟨_, hE 5 exampleGSigmaPerm⟩⟩

/-- **Concrete witness for Example `\label{example:3_layer_graph}` (`main.tex:707–764`)**:
for `n = 6`, `A = {0, 1, 3, 4, 5}` (1-indexed `{1, 2, 4, 5, 6}`) and `B = {0, 1, 2, 4}` (1-indexed
`{1, 2, 3, 5}`), we have `#A = 5`, `#B = 4`, `#(A ∆ B) = 3`, `#(A ∩ B) = 3`, and `\rAddPar(a, b)`
is unsatisfiable with both DRAT⁻ and ER refutations. -/
theorem example_3_layer_graph_witness :
    let A : Finset (Fin 6) := {0, 1, 3, 4, 5}
    let B : Finset (Fin 6) := {0, 1, 2, 4}
    #A = 5 ∧ #B = 4 ∧ #(symmDiff A B) = 3 ∧ #(A ∩ B) = 3 ∧
    ¬ (rAddParId A B (idOrder A) (idOrder B)).Satisfiable ∧
    (∃ k, DRATMinusRefutesInSize (rAddParId A B (idOrder A) (idOrder B)) k) ∧
    (∃ s, ERRefutesInSize (rAddParId A B (idOrder A) (idOrder B)) s) := by
  intro A B
  obtain ⟨C1, hD⟩ := theorem_drat_rAddParId
  obtain ⟨C2, hE⟩ := theorem_er_rAddParId
  exact ⟨by decide, by decide, by decide, by decide,
    rAddPar_not_satisfiable A B (idOrder A) (idOrder B) (idOrder (symmDiff A B)),
    ⟨_, hD 6 A B (idOrder A) (idOrder B)⟩,
    ⟨_, hE 6 A B (idOrder A) (idOrder B)⟩⟩

/-- **Concrete witness for the Dubois cyclic-shift example (`main.tex:524–531`)**:
for `n = 4` and the cyclic shift `σ = (3, 0, 1, 2)`, `\rPar(4, \sigma)` is unsatisfiable and
admits both DRAT⁻ and ER refutations. -/
theorem example_dubois_rPar_witness :
    let σ : Equiv.Perm (Fin 4) :=
      { toFun := fun | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2
        invFun := fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0
        left_inv := fun x => by fin_cases x <;> rfl
        right_inv := fun x => by fin_cases x <;> rfl }
    ¬ (rPar 4 σ).Satisfiable ∧
    (Multigraph.toSimpleGraph (rParEnds 4 (by omega) σ)).Connected ∧
    (∃ k, DRATMinusRefutesInSize (rPar 4 σ) k) ∧
    (∃ s, ERRefutesInSize (rPar 4 σ) s) := by
  intro σ
  obtain ⟨C1, hD⟩ := theorem_drat_rPar
  obtain ⟨C2, hE⟩ := theorem_er_rPar
  exact ⟨rPar_not_satisfiable 4 σ, rParEnds_connected 4 (by omega) σ,
    ⟨_, hD 4 σ⟩, ⟨_, hE 4 σ⟩⟩

/-- **Concrete witness for `theorem_drat_rAddPar` and `theorem_er_rAddPar` with non-identity
`σ_c`**: instantiates both general 3-layer upper bounds on Example 4 (`n = 6`,
`A = {0, 1, 3, 4, 5}`, `B = {0, 1, 2, 4}`) equipped with `favorableOrder`. -/
theorem example_3_layer_graph_favorable_witness :
    let A : Finset (Fin 6) := {0, 1, 3, 4, 5}
    let B : Finset (Fin 6) := {0, 1, 2, 4}
    let σ_c := favorableOrder A B (idOrder A) (idOrder B)
    ¬ (rAddPar A B (idOrder A) (idOrder B) σ_c).Satisfiable ∧
    (∃ k, DRATMinusRefutesInSize (rAddPar A B (idOrder A) (idOrder B) σ_c) k) ∧
    (∃ s, ERRefutesInSize (rAddPar A B (idOrder A) (idOrder B) σ_c) s) := by
  intro A B σ_c
  obtain ⟨C1, hD⟩ := theorem_drat_rAddPar
  obtain ⟨C2, hE⟩ := theorem_er_rAddPar
  exact ⟨rAddPar_not_satisfiable A B (idOrder A) (idOrder B) σ_c,
    ⟨_, hD 6 A B (idOrder A) (idOrder B) σ_c⟩,
    ⟨_, hE 6 A B (idOrder A) (idOrder B) σ_c⟩⟩

/-- **Concrete specialization witness for Preliminaries Theorem 5
(`linear_tw_resolution_lower_bound`)**: instantiates the degree-`3` linear-treewidth lower bound
directly on the Tseitin multigraph family `rParEnds` of `rPar(n, σ)`. -/
theorem witness_linear_tw_rPar_specialization :
    ∃ α > (0 : ℝ), ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)),
      N₀ ≤ Fintype.card (RParVertex n) →
      (1 / 4096 : ℝ) * (Fintype.card (RParVertex n) : ℝ) ≤
        ((Multigraph.toSimpleGraph (rParEnds n hn σ)).treewidth : ℝ) →
      ∀ s : ℕ, (rPar n σ).RefutableInSize s →
        (2 : ℝ) ^ (α * (Fintype.card (RParVertex n) : ℝ)) ≤ s := by
  obtain ⟨α, hα, N₀, hlin⟩ :=
    linear_tw_resolution_lower_bound 3 (by omega) (c := (1 / 4096 : ℝ)) (by norm_num)
  refine ⟨α, hα, N₀, fun n hn σ hN htw s hs => ?_⟩
  exact hlin (RParVertex n) (RParVar n) (rParEnds n hn σ) (rParCharge n hn σ) hN
    (rParEnds_connected n hn σ) (rParEnds_loopless n hn σ)
    (fun v => (rParEnds_degree_eq_three n hn σ v).le) htw s
    ((rPar_refutableInSize_iff_tseitin n hn σ s).1 hs)

/-- **Non-vacuity witness for Introduction Theorem 1 (`theorem_hard_formulas`)**: exhibits
arbitrarily large `n` and permutations `σ ∈ Equiv.Perm (Fin n)` whose `rPar(n, σ)` formulas
require resolution refutations of size at least `2 ^ (α * n)`. -/
theorem witness_hard_rPar_exists :
    ∃ α > (0 : ℝ), ∀ N : ℕ, ∃ n ≥ N, ∃ σ : Equiv.Perm (Fin n),
      ∀ s : ℕ, (rPar n σ).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s := by
  obtain ⟨α, hα, htend⟩ := theorem_hard_formulas
  have hev : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) < probPerm n (fun σ =>
        ∀ s : ℕ, (rPar n σ).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s) :=
    htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨α, hα, fun N => ?_⟩
  let n := max N N₀
  refine ⟨n, le_max_left _ _, ?_⟩
  have hgt := hN₀ n (le_max_right _ _)
  by_contra hnone
  have hle : probPerm n (fun σ =>
      ∀ s : ℕ, (rPar n σ).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s) ≤
      probPerm n (fun σ =>
      ¬ ∀ s : ℕ, (rPar n σ).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s) :=
    probPerm_mono fun σ hσ => (hnone ⟨σ, hσ⟩).elim
  rw [probPerm_not] at hle
  linarith

/-- **Non-vacuity witness for Introduction Theorem 2 (`theorem_hard_formulas_3layers`)**:
exhibits arbitrarily large `n` and 3-layer instances `(A, B, σ_a, σ_b)` whose `rAddParId` formulas
require resolution refutations of size at least `2 ^ (α * n)`. -/
theorem witness_hard_rAddPar_exists :
    ∃ α > (0 : ℝ), ∀ N : ℕ, ∃ n ≥ N, ∃ (A B : Finset (Fin n))
      (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B),
      ∀ s : ℕ, (rAddParId A B σ_a σ_b).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s := by
  obtain ⟨α, hα, htend⟩ := theorem_hard_formulas_3layers
  have hev : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) < probRAddPar n (fun A B σ_a σ_b =>
        ∀ s : ℕ, (rAddParId A B σ_a σ_b).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s) :=
    htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨α, hα, fun N => ?_⟩
  let n := max N N₀
  refine ⟨n, le_max_left _ _, ?_⟩
  have hgt := hN₀ n (le_max_right _ _)
  by_contra hnone
  have hle : probRAddPar n (fun A B σ_a σ_b =>
      ∀ s : ℕ, (rAddParId A B σ_a σ_b).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s) ≤
      probRAddPar n (fun A B σ_a σ_b =>
      ¬ ∀ s : ℕ, (rAddParId A B σ_a σ_b).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s) :=
    probRAddPar_mono fun A B σ_a σ_b h => (hnone ⟨A, B, σ_a, σ_b, h⟩).elim
  rw [probRAddPar_not] at hle
  linarith

end ConcreteWitnesses

end Papers.arxiv_2402_00542
