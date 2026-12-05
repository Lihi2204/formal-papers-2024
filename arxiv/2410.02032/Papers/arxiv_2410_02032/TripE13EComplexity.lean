module

public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs
public import Papers.arxiv_2410_02032.EquivalenceClasses
public import Papers.arxiv_2410_02032.TripE13EDynamics
public import Papers.arxiv_2410_02032.TripE13EFactors
public import Papers.arxiv_2410_02032.TripE13ESequences

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrity, Otto Vaughn Osterman, "On
   the Factor Complexity Associated with a Family of Multidimensional Continued Fraction
   Algorithms", arXiv:2410.02032, https://arxiv.org/abs/2410.02032. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Factor Complexity for `T(e, 13, e)` and Equivalence Class Theorem

Formalization of the end of Section 9.3 (`lem:e-13-e-complete`, `lem:e-13-e-cases`,
`th:e-13-e-complexity`) and Theorem `conj:e-13-e` (Section 6 / Section 9.3) of Garrity–Osterman
(`arXiv:2410.02032`), proved under standard Lean axioms.

## Main declarations
* `lem_e13e_complete`: every Type 1 (resp. Type 2) right special factor of `gaussLangE13E kseq`
  is a suffix of `seqVE13E kseq m` (resp. `seqWE13E kseq m`) for some `m : ℕ`.
* `lem_e13e_cases`: characterization of conditions `(I), (II), (I'), (II')` via empty,
  eventually constant, and length-unbounded behavior of `seqVE13E` and `seqWE13E`.
* `factorComplexity_gaussLangE13E_zero`, `factorComplexity_gaussLangE13E_one`,
  `factorComplexity_gaussLangE13E_succ_sub`, `th_e13e_complexity`: exact factor complexity
  trichotomy for `gaussLangE13E kseq` across all `n : ℕ`.
* `conj_e13e_of_gauss`, `conj_e13e_of_tripEquiv`, `counterexample_conj_e13e_finite_zeros`:
  complexity trichotomy for all 12 triples in the equivalence class of `(e, 13, e)` under
  Gauss coding sequences, together with the counterexample `seq ≡ 1` showing why
  `HasInfinitelyManyZeros` (from the Gauss-coding reduction) is required in `conj:e-13-e`.
-/

public section

namespace Papers.arxiv_2410_02032

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide

/-! ### 1. Completeness of `v_m` and `w_m` (`lem:e-13-e-complete`, L2601) -/

private def gPreC (k : ℕ) (c : Fin 3) : Word3 := match c with
  | 0 => List.replicate (k + 1) 0 | 1 => List.replicate k 0 | 2 => []

private def gLastC (c : Fin 3) : Fin 3 := match c with | 0 => 2 | 1 => 2 | 2 => 1

private lemma g_eq_pre_lastC (k : ℕ) (c : Fin 3) :
    gaussSubstE13E k c = gPreC k c ++ [gLastC c] := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp [gPreC, gLastC]

private lemma gLastC_ne_zero (c : Fin 3) : gLastC c ≠ 0 := by
  rcases fin3_cases c with rfl | rfl | rfl <;> decide

private lemma length_le_substWord_gauss (k : ℕ) (v : Word3) :
    v.length ≤ (substWord (gaussSubstE13E k) v).length := by
  induction v with
  | nil => simp
  | cons a _ ih =>
    have ha := (gaussSubstE13E_nonErasing k).length_pos a
    simp only [List.length_cons, substWord_cons, List.length_append]; omega

private lemma q_le_gPreC_of_rep_eq {k q : ℕ} {w rest : Word3} {c₀ : Fin 3}
    (heq : List.replicate q 0 ++ w = gPreC k c₀ ++ [gLastC c₀] ++ rest) :
    q ≤ (gPreC k c₀).length := by
  by_contra! hlt
  have hget := congrArg (fun l ↦ l[(gPreC k c₀).length]?) heq
  have h1 : (List.replicate q (0 : Fin 3) ++ w)[(gPreC k c₀).length]? = some (0 : Fin 3) := by
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
    simp
  have h2 : (gPreC k c₀ ++ [gLastC c₀] ++ rest)[(gPreC k c₀).length]? = some (gLastC c₀) := by
    rw [List.append_assoc, List.getElem?_append_right le_rfl]
    simp
  rw [h1, h2, Option.some.injEq] at hget
  exact gLastC_ne_zero c₀ hget.symm

private lemma length_ante_type1_le {k q : ℕ} {w v : Word3} (hv : v ≠ [])
    (heq : List.replicate q 0 ++ w =
      substWord (gaussSubstE13E k) v ++ List.replicate k 0) :
    v.length + k ≤ w.length := by
  cases v with
  | nil => exact absurd rfl hv
  | cons c₀ v_rest =>
    rw [substWord_cons, g_eq_pre_lastC, List.append_assoc, List.append_assoc] at heq
    have hq : q ≤ (gPreC k c₀).length := q_le_gPreC_of_rep_eq (by
      simpa [List.append_assoc] using heq)
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at hlen
    have hvlen := length_le_substWord_gauss k v_rest
    simp only [List.length_cons]
    omega

private lemma length_ante_type2_le {k q : ℕ} {w v : Word3} (hv : v ≠ [])
    (heq : List.replicate q 0 ++ w = substWord (gaussSubstE13E k) v) :
    v.length ≤ w.length := by
  cases v with
  | nil => exact absurd rfl hv
  | cons c₀ v_rest =>
    rw [substWord_cons, g_eq_pre_lastC, List.append_assoc] at heq
    have hq : q ≤ (gPreC k c₀).length := q_le_gPreC_of_rep_eq (by
      simpa [List.append_assoc] using heq)
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at hlen
    have hvlen := length_le_substWord_gauss k v_rest
    simp only [List.length_cons]
    omega

private lemma not_condI_of_type1_rs {kseq : ℕ → ℕ} {n : ℕ} {w : Word3}
    (hrs : (gaussLangSeqE13E kseq n).IsRightSpecial w) (ht1 : IsType1E13E w) :
    ¬ CondI (shiftSeqE13E kseq n) := by
  obtain ⟨u, a, rfl, ha⟩ := (isType1E13E_iff _).1 ht1
  have h0 := ((isRightSpecial_type1_iff_e13e ((isType1E13E_iff _).2 ⟨u, a, rfl, ha⟩)).1 hrs).1
  have ha0 : [a, 0] ∈ gaussLangSeqE13E kseq n :=
    (gaussLangSeqE13E kseq n).append_left_mem (u := u) (by simpa [List.append_assoc] using h0)
  rcases ha with rfl | rfl
  · have hk : 1 ≤ kseq n := (mem_00_gaussLangSeqE13E_iff kseq n).1 ha0
    intro hI
    rw [condI_iff] at hI
    have := hI 0
    simp only [shiftSeqE13E_apply, mul_zero, Nat.add_zero] at this
    omega
  · have hnot := (mem_10_gaussLangSeqE13E_iff kseq n).1 ha0
    intro hI
    rw [condI_iff] at hI
    apply hnot
    rw [condI_iff]
    intro m
    simpa [shiftSeqE13E_apply] using hI m

private lemma not_condII_of_type2_rs {kseq : ℕ → ℕ} {n : ℕ} {w : Word3}
    (hrs : (gaussLangSeqE13E kseq n).IsRightSpecial w) (ht2 : IsType2E13E w) :
    ¬ CondII (shiftSeqE13E kseq n) := by
  obtain ⟨u, rfl⟩ := (isType2E13E_iff _).1 ht2
  have h0 := ((isRightSpecial_type2_iff_e13e ((isType2E13E_iff _).2 ⟨u, rfl⟩)).1 hrs).1
  have h20 : [2, 0] ∈ gaussLangSeqE13E kseq n :=
    (gaussLangSeqE13E kseq n).append_left_mem (u := u) (by simpa [List.append_assoc] using h0)
  have hnot := (mem_20_gaussLangSeqE13E_iff kseq n).1 h20
  intro hII
  rw [condII_iff] at hII
  apply hnot
  rw [condII_iff]
  intro m
  simpa [shiftSeqE13E_apply] using hII m

private lemma gaussLangE13E_shift1 (kseq : ℕ → ℕ) :
    gaussLangE13E (shiftSeqE13E kseq 1) = gaussLangSeqE13E kseq 1 := by
  ext w; simp [gaussLangE13E_def, mem_gaussLangSeqE13E_iff, shiftSeqE13E_apply]

private lemma isSuffix_of_rep0_append_eq {q : ℕ} {w u : Word3}
    (h : List.replicate q 0 ++ w = u) : w <:+ u := ⟨List.replicate q 0, h⟩

private lemma substWord_suffix {A : Type*} (σ : Substitution A) {u v : List A} (h : u <:+ v) :
    substWord σ u <:+ substWord σ v := by
  obtain ⟨p, rfl⟩ := h; rw [substWord_append]; exact ⟨substWord σ p, rfl⟩

private lemma isSuffix_append_right {α : Type*} {u v : List α} (h : u <:+ v) (w : List α) :
    u ++ w <:+ v ++ w := by
  obtain ⟨p, rfl⟩ := h; exact ⟨p, by simp [List.append_assoc]⟩

private lemma lem_e13e_complete_aux (len : ℕ) : ∀ len' ≤ len, ∀ d : ℕ,
    ∀ (kseq : ℕ → ℕ) (w : Word3), w.length ≤ len' →
      (gaussLangE13E kseq).IsRightSpecial w →
      ((IsType1E13E w → (∃ r, 2 * r ≤ d ∧ kseq (2 * r) ≠ 0) → ∃ m, w <:+ seqVE13E kseq m) ∧
       (IsType2E13E w → (∃ r, 2 * r + 1 ≤ d ∧ kseq (2 * r + 1) ≠ 0) →
         ∃ m, w <:+ seqWE13E kseq m)) := by
  induction len using Nat.strong_induction_on with
  | ind len ih_len =>
    intro len' hlen' d
    induction d using Nat.strong_induction_on with
    | ind d ih_d =>
      intro kseq w hwl hrs
      have hrs0 : (gaussLangSeqE13E kseq 0).IsRightSpecial w := by
        simpa [gaussLangE13E_def] using hrs
      refine ⟨fun ht1 ⟨r, hr_le, hr_nz⟩ ↦ ?_, fun ht2 ⟨r, hr_le, hr_nz⟩ ↦ ?_⟩
      · have hw_ne : w ≠ [] := by
          obtain ⟨u, a, rfl, _⟩ := (isType1E13E_iff _).1 ht1; simp
        obtain ⟨q, v, _, _, hveq, hbase | ⟨hv_rs, hv_t2⟩⟩ :=
          (prop_e13e_ante hw_ne hrs0).1 ht1
        · obtain ⟨_, j, _, hj, rfl⟩ := hbase
          refine ⟨1, ?_⟩
          rw [seqVE13E_succ, seqWE13E_zero, substWord_nil, List.nil_append]
          exact ⟨List.replicate (kseq 0 - j) 0, by
            rw [← List.replicate_add, show kseq 0 - j + j = kseq 0 by omega]⟩
        · have hv_ne : v ≠ [] := by
            obtain ⟨u, rfl⟩ := (isType2E13E_iff _).1 hv_t2; simp
          have hvlen := length_ante_type1_le hv_ne hveq
          have hv_rs' : (gaussLangE13E (shiftSeqE13E kseq 1)).IsRightSpecial v := by
            rwa [gaussLangE13E_shift1]
          have hsub_ih : ∃ m, v <:+ seqWE13E (shiftSeqE13E kseq 1) m := by
            by_cases hk0 : kseq 0 = 0
            · have hrpos : 1 ≤ r := by
                rcases Nat.eq_zero_or_pos r with rfl | hpos
                · exact absurd hk0 hr_nz
                · exact hpos
              have hd' : 2 * (r - 1) + 1 < d := by omega
              have hnz' : shiftSeqE13E kseq 1 (2 * (r - 1) + 1) ≠ 0 := by
                rw [shiftSeqE13E_apply, show 1 + (2 * (r - 1) + 1) = 2 * r by omega]
                exact hr_nz
              exact (ih_d (2 * (r - 1) + 1) hd' (shiftSeqE13E kseq 1) v
                (by omega) hv_rs').2 hv_t2 ⟨r - 1, le_rfl, hnz'⟩
            · have hv_rs'' : (gaussLangSeqE13E (shiftSeqE13E kseq 1) 0).IsRightSpecial v := by
                rwa [← gaussLangE13E_def, gaussLangE13E_shift1]
              have hnotII : ¬ CondII (shiftSeqE13E (shiftSeqE13E kseq 1) 0) :=
                not_condII_of_type2_rs hv_rs'' hv_t2
              rw [condII_iff] at hnotII
              push Not at hnotII
              obtain ⟨r', hr'⟩ := hnotII
              have hnz' : shiftSeqE13E kseq 1 (2 * r' + 1) ≠ 0 := by
                simpa [shiftSeqE13E_apply] using hr'
              have hvlt : v.length < len := by omega
              exact (ih_len v.length hvlt v.length le_rfl (2 * r' + 1)
                (shiftSeqE13E kseq 1) v le_rfl hv_rs').2 hv_t2 ⟨r', le_rfl, hnz'⟩
          obtain ⟨m, hm⟩ := hsub_ih
          refine ⟨m + 1, ?_⟩
          rw [seqVE13E_succ]
          exact (isSuffix_of_rep0_append_eq hveq).trans
            (isSuffix_append_right (substWord_suffix (gaussSubstE13E (kseq 0)) hm) _)
      · have hw_ne : w ≠ [] := by obtain ⟨u, rfl⟩ := (isType2E13E_iff _).1 ht2; simp
        obtain ⟨q, v, _, _, hveq, hv_rs, hv_t1⟩ := (prop_e13e_ante hw_ne hrs0).2 ht2
        have hv_ne : v ≠ [] := by
          obtain ⟨u, a, rfl, _⟩ := (isType1E13E_iff _).1 hv_t1; simp
        have hvlen := length_ante_type2_le hv_ne hveq
        have hv_rs' : (gaussLangE13E (shiftSeqE13E kseq 1)).IsRightSpecial v := by
          rwa [gaussLangE13E_shift1]
        have hd' : 2 * r < d := by omega
        have hnz' : shiftSeqE13E kseq 1 (2 * r) ≠ 0 := by
          rw [shiftSeqE13E_apply, show 1 + 2 * r = 2 * r + 1 by omega]
          exact hr_nz
        obtain ⟨m, hm⟩ := (ih_d (2 * r) hd' (shiftSeqE13E kseq 1) v
          (by omega) hv_rs').1 hv_t1 ⟨r, le_rfl, hnz'⟩
        refine ⟨m + 1, ?_⟩
        rw [seqWE13E_succ]
        have hm' : v <:+ seqVE13E (shiftSeqE13E kseq 1) (m + 1) :=
          hm.trans ((lem_e13e_ordered (shiftSeqE13E kseq 1)).1 (Nat.le_succ m))
        exact (isSuffix_of_rep0_append_eq hveq).trans
          (substWord_suffix (gaussSubstE13E (kseq 0)) hm')

/-- Completeness of `seqVE13E` and `seqWE13E` (`lem:e-13-e-complete`, `L2601`): every Type 1
right special factor of `gaussLangE13E kseq` is a suffix of `seqVE13E kseq m` for some `m : ℕ`,
and every Type 2 right special factor is a suffix of `seqWE13E kseq m` for some `m : ℕ`. -/
theorem lem_e13e_complete (kseq : ℕ → ℕ) {w : Word3}
    (hrs : (gaussLangE13E kseq).IsRightSpecial w) :
    (IsType1E13E w → ∃ m : ℕ, w <:+ seqVE13E kseq m) ∧
    (IsType2E13E w → ∃ m : ℕ, w <:+ seqWE13E kseq m) := by
  have hrs0 : (gaussLangSeqE13E kseq 0).IsRightSpecial w := by
    simpa [gaussLangE13E_def] using hrs
  refine ⟨fun ht1 ↦ ?_, fun ht2 ↦ ?_⟩
  · have hnotI : ¬ CondI (shiftSeqE13E kseq 0) := not_condI_of_type1_rs hrs0 ht1
    rw [condI_iff] at hnotI
    push Not at hnotI
    obtain ⟨r, hr⟩ := hnotI
    have hr' : kseq (2 * r) ≠ 0 := by simpa [shiftSeqE13E_apply] using hr
    exact (lem_e13e_complete_aux w.length w.length le_rfl (2 * r) kseq w le_rfl hrs).1
      ht1 ⟨r, le_rfl, hr'⟩
  · have hnotII : ¬ CondII (shiftSeqE13E kseq 0) := not_condII_of_type2_rs hrs0 ht2
    rw [condII_iff] at hnotII
    push Not at hnotII
    obtain ⟨r, hr⟩ := hnotII
    have hr' : kseq (2 * r + 1) ≠ 0 := by simpa [shiftSeqE13E_apply] using hr
    exact (lem_e13e_complete_aux w.length w.length le_rfl (2 * r + 1) kseq w le_rfl hrs).2
      ht2 ⟨r, le_rfl, hr'⟩

/-! ### 2. Sequence Cases for Conditions `(I), (II), (I'), (II')` (`lem:e-13-e-cases`, L2605) -/

private lemma shiftSeqE13E_shiftSeqE13E (kseq : ℕ → ℕ) (a b : ℕ) :
    shiftSeqE13E (shiftSeqE13E kseq a) b = shiftSeqE13E kseq (a + b) :=
  funext fun r ↦ by simp [shiftSeqE13E_apply, Nat.add_assoc]

private lemma condI_shift2 {kseq : ℕ → ℕ} (h : CondI kseq) :
    CondI (shiftSeqE13E kseq 2) := by
  rw [condI_iff] at h ⊢
  intro m; rw [shiftSeqE13E_apply, show 2 + 2 * m = 2 * (m + 1) by omega]; exact h (m + 1)

private lemma condII_shift2 {kseq : ℕ → ℕ} (h : CondII kseq) :
    CondII (shiftSeqE13E kseq 2) := by
  rw [condII_iff] at h ⊢
  intro m; rw [shiftSeqE13E_apply, show 2 + (2 * m + 1) = 2 * (m + 1) + 1 by omega]; exact h (m + 1)

/-- Under condition `(I)`, `seqVE13E kseq m = []` for all `m`. -/
theorem seqVE13E_eq_nil_of_condI {kseq : ℕ → ℕ} (h : CondI kseq) (m : ℕ) :
    seqVE13E kseq m = [] := by
  induction m generalizing kseq with
  | zero => simp
  | succ m ih =>
    have hk0 : kseq 0 = 0 := by simpa using (condI_iff kseq).1 h 0
    rw [seqVE13E_recur, hk0, ih (condI_shift2 h), substWord_nil, List.replicate_zero,
      List.nil_append]

/-- Under condition `(II)`, `seqWE13E kseq m = []` for all `m`. -/
theorem seqWE13E_eq_nil_of_condII {kseq : ℕ → ℕ} (h : CondII kseq) (m : ℕ) :
    seqWE13E kseq m = [] := by
  induction m generalizing kseq with
  | zero => simp
  | succ m ih =>
    have hk1 : kseq 1 = 0 := by simpa using (condII_iff kseq).1 h 0
    rw [seqWE13E_recur, hk1, ih (condII_shift2 h), substWord_nil, List.replicate_zero,
      substWord_nil, List.nil_append]

private lemma substWord_id {A : Type*} (w : List A) : substWord List.singleton w = w := by
  induction w with | nil => rfl | cons _ _ ih => rw [substWord_cons, List.singleton, ih]; rfl

private lemma compSubst_assoc {A : Type*} (σ₁ σ₂ σ₃ : Substitution A) :
    compSubst (compSubst σ₁ σ₂) σ₃ = compSubst σ₁ (compSubst σ₂ σ₃) :=
  funext fun a ↦ by simp only [compSubst_apply, substWord_compSubst]

private lemma compSubst_singleton_left {A : Type*} (σ : Substitution A) :
    compSubst List.singleton σ = σ := funext fun a ↦ substWord_id (σ a)

private lemma codingSubst_shift {A : Type*} (σ : ℕ → Substitution A) (a b : ℕ) :
    codingSubst σ (a + b) =
      compSubst (codingSubst σ a) (codingSubst (fun r ↦ σ (a + r)) b) := by
  induction b with
  | zero =>
    funext x; rw [Nat.add_zero, compSubst_apply, codingSubst_zero]
    exact (substWord_singleton (codingSubst σ a) x).symm
  | succ b ih =>
    rw [← add_assoc, codingSubst_succ, ih, codingSubst_succ, compSubst_assoc]

private lemma codingSubst_shift2 (kseq : ℕ → ℕ) (n : ℕ) :
    codingSubst (fun r ↦ gaussSubstE13E (kseq r)) (2 * (n + 1)) =
      compSubst (compSubst (gaussSubstE13E (kseq 0)) (gaussSubstE13E (kseq 1)))
        (codingSubst (fun r ↦ gaussSubstE13E (shiftSeqE13E kseq 2 r)) (2 * n)) := by
  rw [show 2 * (n + 1) = 2 + 2 * n by omega, codingSubst_shift]
  congr 1
  · rw [show (2 : ℕ) = 1 + 1 by rfl, codingSubst_succ, codingSubst_succ, codingSubst_zero,
      compSubst_singleton_left]
  · funext r; simp [shiftSeqE13E_apply]

/-- Two-step `(n + d)` decomposition `(vm-vn)` (`L2638`) for `seqVE13E`. -/
theorem seqVE13E_add (kseq : ℕ → ℕ) (n d : ℕ) :
    seqVE13E kseq (n + d) =
      substWord (codingSubst (fun r ↦ gaussSubstE13E (kseq r)) (2 * n))
        (seqVE13E (shiftSeqE13E kseq (2 * n)) d) ++ seqVE13E kseq n := by
  induction n generalizing kseq d with
  | zero =>
    rw [Nat.zero_add, Nat.mul_zero, codingSubst_zero, seqVE13E_zero, List.append_nil,
      show shiftSeqE13E kseq 0 = kseq from funext fun r ↦ by simp [shiftSeqE13E_apply],
      substWord_id]
  | succ n ih =>
    rw [show n + 1 + d = n + d + 1 by omega, seqVE13E_recur,
      ih (shiftSeqE13E kseq 2) d, substWord_append, substWord_compSubst,
      codingSubst_shift2 kseq n, shiftSeqE13E_shiftSeqE13E,
      show 2 + 2 * n = 2 * (n + 1) by omega, List.append_assoc,
      seqVE13E_recur kseq n]
    simp only [substWord_compSubst]

/-- Two-step `(n + d)` decomposition (`L2638`) for `seqWE13E`. -/
theorem seqWE13E_add (kseq : ℕ → ℕ) (n d : ℕ) :
    seqWE13E kseq (n + d) =
      substWord (codingSubst (fun r ↦ gaussSubstE13E (kseq r)) (2 * n))
        (seqWE13E (shiftSeqE13E kseq (2 * n)) d) ++ seqWE13E kseq n := by
  induction n generalizing kseq d with
  | zero =>
    rw [Nat.zero_add, Nat.mul_zero, codingSubst_zero, seqWE13E_zero, List.append_nil,
      show shiftSeqE13E kseq 0 = kseq from funext fun r ↦ by simp [shiftSeqE13E_apply],
      substWord_id]
  | succ n ih =>
    rw [show n + 1 + d = n + d + 1 by omega, seqWE13E_recur,
      ih (shiftSeqE13E kseq 2) d, substWord_append, substWord_compSubst,
      codingSubst_shift2 kseq n, shiftSeqE13E_shiftSeqE13E,
      show 2 + 2 * n = 2 * (n + 1) by omega, List.append_assoc,
      seqWE13E_recur kseq n]
    simp only [substWord_compSubst]

private lemma nonErasing_codingSubst_e13e (kseq : ℕ → ℕ) (m : ℕ) :
    NonErasing (codingSubst (fun r ↦ gaussSubstE13E (kseq r)) m) := by
  induction m with
  | zero => intro a; exact List.cons_ne_nil a []
  | succ m ih =>
    intro a; rw [codingSubst_succ, compSubst_apply, substWord_apply]
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (gaussSubstE13E_nonErasing (kseq m) a)
    exact fun hnil ↦ ih b (List.flatMap_eq_nil_iff.1 hnil b hb)

private lemma length_le_substWord_nonErasing {A : Type*} {σ : Substitution A}
    (hσ : NonErasing σ) (v : List A) : v.length ≤ (substWord σ v).length := by
  induction v with
  | nil => simp
  | cons a _ ih =>
    have ha := hσ.length_pos a
    simp only [List.length_cons, substWord_cons, List.length_append]; omega

/-- Step length growth for `seqVE13E`: `|v_{n+1}| ≥ |v_n| + k_{2n}`. -/
theorem length_seqVE13E_succ_ge (kseq : ℕ → ℕ) (n : ℕ) :
    (seqVE13E kseq n).length + kseq (2 * n) ≤ (seqVE13E kseq (n + 1)).length := by
  rw [seqVE13E_add kseq n 1, List.length_append, seqVE13E_succ, seqWE13E_zero, substWord_nil,
    List.nil_append, shiftSeqE13E_apply, Nat.add_zero]
  have hlen := length_le_substWord_nonErasing (nonErasing_codingSubst_e13e kseq (2 * n))
    (List.replicate (kseq (2 * n)) 0)
  rw [List.length_replicate] at hlen
  omega

/-- Step length growth for `seqWE13E`: `|w_{n+1}| ≥ |w_n| + k_{2n+1}`. -/
theorem length_seqWE13E_succ_ge (kseq : ℕ → ℕ) (n : ℕ) :
    (seqWE13E kseq n).length + kseq (2 * n + 1) ≤ (seqWE13E kseq (n + 1)).length := by
  rw [seqWE13E_add kseq n 1, List.length_append, seqWE13E_recur, seqWE13E_zero, substWord_nil,
    List.nil_append]
  simp only [shiftSeqE13E_apply, Nat.add_zero]
  have h1 := length_le_substWord_gauss (kseq (2 * n)) (List.replicate (kseq (2 * n + 1)) 0)
  have h2 := length_le_substWord_nonErasing (nonErasing_codingSubst_e13e kseq (2 * n))
    (substWord (gaussSubstE13E (kseq (2 * n))) (List.replicate (kseq (2 * n + 1)) 0))
  rw [List.length_replicate] at h1
  omega

/-- If `¬ CondI' kseq`, then `(seqVE13E kseq m).length` is unbounded. -/
theorem unbounded_length_seqVE13E_of_not_condI' {kseq : ℕ → ℕ} (h : ¬ CondI' kseq) (B : ℕ) :
    ∃ m : ℕ, B ≤ (seqVE13E kseq m).length := by
  rw [condI'_iff] at h
  push Not at h
  induction B with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨m₀, hm₀⟩ := ih
    obtain ⟨n, hn_ge, hn_nz⟩ := h m₀
    refine ⟨n + 1, ?_⟩
    have hmono := ((lem_e13e_ordered kseq).1 hn_ge).length_le
    have hstep := length_seqVE13E_succ_ge kseq n
    omega

/-- If `¬ CondII' kseq`, then `(seqWE13E kseq m).length` is unbounded. -/
theorem unbounded_length_seqWE13E_of_not_condII' {kseq : ℕ → ℕ} (h : ¬ CondII' kseq) (B : ℕ) :
    ∃ m : ℕ, B ≤ (seqWE13E kseq m).length := by
  rw [condII'_iff] at h
  push Not at h
  induction B with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨m₀, hm₀⟩ := ih
    obtain ⟨n, hn_ge, hn_nz⟩ := h m₀
    refine ⟨n + 1, ?_⟩
    have hmono := ((lem_e13e_ordered kseq).2.1 hn_ge).length_le
    have hstep := length_seqWE13E_succ_ge kseq n
    omega

/-- Condition `(I')` holds iff `seqVE13E kseq` is eventually constant. -/
theorem condI'_iff_eventually_const_seqVE13E (kseq : ℕ → ℕ) :
    CondI' kseq ↔ ∃ N : ℕ, ∃ L : Word3, ∀ m ≥ N, seqVE13E kseq m = L := by
  rw [condI'_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, seqVE13E kseq N, fun m hm ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hI : CondI (shiftSeqE13E kseq (2 * N)) := (condI_iff _).2 fun r ↦ by
      rw [shiftSeqE13E_apply, show 2 * N + 2 * r = 2 * (N + r) by omega]
      exact hN (N + r) (by omega)
    rw [seqVE13E_add, seqVE13E_eq_nil_of_condI hI d, substWord_nil, List.nil_append]
  · rintro ⟨N, L, hL⟩
    by_contra hnot
    rw [← condI'_iff] at hnot
    obtain ⟨m, hm⟩ := unbounded_length_seqVE13E_of_not_condI' hnot (L.length + 1)
    by_cases hmN : N ≤ m
    · rw [hL m hmN] at hm; omega
    · have hle := ((lem_e13e_ordered kseq).1 (by omega : m ≤ N)).length_le
      rw [hL N le_rfl] at hle; omega

/-- Condition `(II')` holds iff `seqWE13E kseq` is eventually constant. -/
theorem condII'_iff_eventually_const_seqWE13E (kseq : ℕ → ℕ) :
    CondII' kseq ↔ ∃ N : ℕ, ∃ L : Word3, ∀ m ≥ N, seqWE13E kseq m = L := by
  rw [condII'_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, seqWE13E kseq N, fun m hm ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hII : CondII (shiftSeqE13E kseq (2 * N)) := (condII_iff _).2 fun r ↦ by
      rw [shiftSeqE13E_apply, show 2 * N + (2 * r + 1) = 2 * (N + r) + 1 by omega]
      exact hN (N + r) (by omega)
    rw [seqWE13E_add, seqWE13E_eq_nil_of_condII hII d, substWord_nil, List.nil_append]
  · rintro ⟨N, L, hL⟩
    by_contra hnot
    rw [← condII'_iff] at hnot
    obtain ⟨m, hm⟩ := unbounded_length_seqWE13E_of_not_condII' hnot (L.length + 1)
    by_cases hmN : N ≤ m
    · rw [hL m hmN] at hm; omega
    · have hle := ((lem_e13e_ordered kseq).2.1 (by omega : m ≤ N)).length_le
      rw [hL N le_rfl] at hle; omega

/-- Complete characterization of `{v_m}` and `{w_m}` under `(I), (II), (I'), (II')`
(`lem:e-13-e-cases`, `L2605`). -/
theorem lem_e13e_cases (kseq : ℕ → ℕ) :
    (CondI kseq → ∀ m, seqVE13E kseq m = []) ∧
    (CondII kseq → ∀ m, seqWE13E kseq m = []) ∧
    (CondI' kseq ↔ ∃ N L, ∀ m ≥ N, seqVE13E kseq m = L) ∧
    (CondII' kseq ↔ ∃ N L, ∀ m ≥ N, seqWE13E kseq m = L) ∧
    (¬ CondI' kseq → ∀ B, ∃ m, B ≤ (seqVE13E kseq m).length) ∧
    (¬ CondII' kseq → ∀ B, ∃ m, B ≤ (seqWE13E kseq m).length) :=
  ⟨seqVE13E_eq_nil_of_condI, seqWE13E_eq_nil_of_condII,
    condI'_iff_eventually_const_seqVE13E kseq, condII'_iff_eventually_const_seqWE13E kseq,
    unbounded_length_seqVE13E_of_not_condI', unbounded_length_seqWE13E_of_not_condII'⟩

/-! ### 3. Factor Complexity of `gaussLangE13E` (`th:e-13-e-complexity`, L2444) -/

/-- `factorComplexity (gaussLangE13E kseq) 0 = 1`. -/
theorem factorComplexity_gaussLangE13E_zero (kseq : ℕ → ℕ) :
    factorComplexity (gaussLangE13E kseq) 0 = 1 := by
  rw [gaussLangE13E_def]
  exact factorComplexity_zero_of_nil_mem (nil_mem_gaussLangSeqE13E kseq 0)

/-- `factorComplexity (gaussLangE13E kseq) 1 = 3`. -/
theorem factorComplexity_gaussLangE13E_one (kseq : ℕ → ℕ) :
    factorComplexity (gaussLangE13E kseq) 1 = 3 := by
  rw [factorComplexity_def]
  have heq : languageOfLength (gaussLangE13E kseq) 1 = Set.range (fun c : Fin 3 ↦ [c]) := by
    ext w
    simp only [mem_languageOfLength_iff, mem_gaussLangE13E_iff, Set.mem_range]
    constructor
    · rintro ⟨_, hlen⟩
      cases w with
      | nil => simp at hlen
      | cons c w' =>
        simp only [List.length_cons] at hlen
        obtain rfl : w' = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨letter_mem_gaussLangSeqE13E kseq 0 c, rfl⟩
  rw [heq, Set.ncard_range_of_injective (fun a b h ↦ by simpa using h), Nat.card_fin]

private lemma isRightSpecial_suffix_of_ne_nil {A : Type*} [Finite A] {L : Language A}
    {u v : List A} (_hu : u ≠ []) (huv : u <:+ v) (hv : L.IsRightSpecial v) :
    L.IsRightSpecial u := by
  obtain ⟨p, rfl⟩ := huv
  rw [Language.isRightSpecial_iff] at hv ⊢
  refine hv.trans (Set.ncard_le_ncard (fun b hb ↦ ?_) (Set.toFinite _))
  rw [mem_rightExtensions_iff] at hb ⊢
  exact L.append_left_mem (u := p) (by simpa [List.append_assoc] using hb)

private lemma isType1_suffix_of_ne_nil {u v : Word3} (hu : u ≠ []) (huv : u <:+ v)
    (hv : IsType1E13E v) : IsType1E13E u := by
  obtain ⟨p, hp⟩ := huv
  obtain ⟨v', a, hva, ha⟩ := (isType1E13E_iff _).1 hv
  have hu_snoc : ∃ u' b, u = u' ++ [b] := by
    induction u using List.reverseRecOn with
    | nil => exact absurd rfl hu
    | append_singleton u' b _ => exact ⟨u', b, rfl⟩
  obtain ⟨u', b, rfl⟩ := hu_snoc
  have heq : (p ++ u') ++ [b] = v' ++ [a] := by rw [List.append_assoc, hp, hva]
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq] at hrev
  obtain ⟨rfl, _⟩ := hrev
  exact (isType1E13E_iff _).2 ⟨u', b, rfl, ha⟩

private lemma isType2_suffix_of_ne_nil {u v : Word3} (hu : u ≠ []) (huv : u <:+ v)
    (hv : IsType2E13E v) : IsType2E13E u := by
  obtain ⟨p, hp⟩ := huv
  obtain ⟨v', hva⟩ := (isType2E13E_iff _).1 hv
  have hu_snoc : ∃ u' b, u = u' ++ [b] := by
    induction u using List.reverseRecOn with
    | nil => exact absurd rfl hu
    | append_singleton u' b _ => exact ⟨u', b, rfl⟩
  obtain ⟨u', b, rfl⟩ := hu_snoc
  have heq : (p ++ u') ++ [b] = v' ++ [2] := by rw [List.append_assoc, hp, hva]
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq] at hrev
  obtain ⟨rfl, _⟩ := hrev
  exact (isType2E13E_iff _).2 ⟨u', rfl⟩

private lemma suffix_eq_of_length_eq {α : Type*} {u₁ u₂ v : List α}
    (h1 : u₁ <:+ v) (h2 : u₂ <:+ v) (hl : u₁.length = u₂.length) : u₁ = u₂ := by
  obtain ⟨p₁, hp1⟩ := h1
  obtain ⟨p₂, hp2⟩ := h2
  have hlen1 : p₁.length = v.length - u₁.length := by
    have := congrArg List.length hp1; rw [List.length_append] at this; omega
  have hlen2 : p₂.length = v.length - u₂.length := by
    have := congrArg List.length hp2; rw [List.length_append] at this; omega
  have hdrop := congrArg (List.drop (v.length - u₁.length)) (hp1.trans hp2.symm)
  rw [← hlen1, List.drop_left, show p₁.length = p₂.length by omega,
    List.drop_left] at hdrop
  exact hdrop

private lemma exists_suffix_of_le_length {α : Type*} {n : ℕ} {v : List α} (h : n ≤ v.length) :
    ∃ u : List α, u <:+ v ∧ u.length = n := by
  refine ⟨v.drop (v.length - n), List.drop_suffix (v.length - n) v, ?_⟩
  rw [List.length_drop]; omega

private lemma rightSpecial_gaussLangE13E_mem_of_rs {kseq : ℕ → ℕ} {w : Word3}
    (hrs : (gaussLangE13E kseq).IsRightSpecial w) : w ∈ gaussLangE13E kseq := by
  have hne : (rightExtensions (gaussLangE13E kseq) w).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (s := rightExtensions (gaussLangE13E kseq) w)
      (by have := Language.isRightSpecial_iff.1 hrs; omega)
  obtain ⟨b, hb⟩ := hne
  exact (gaussLangE13E kseq).append_right_mem hb

private lemma type1_rs_card_eq {kseq : ℕ → ℕ} {n : ℕ} (_hn : 1 ≤ n) :
    (@Finset.filter Word3 (fun w ↦ (gaussLangE13E kseq).IsRightSpecial w ∧ IsType1E13E w)
      (Classical.decPred _) (languageFinset (gaussLangE13E kseq) n)).card =
      @ite _ (∃ m, n ≤ (seqVE13E kseq m).length) (Classical.propDecidable _) 1 0 := by
  let S := @Finset.filter Word3
    (fun w ↦ (gaussLangE13E kseq).IsRightSpecial w ∧ IsType1E13E w)
    (Classical.decPred _) (languageFinset (gaussLangE13E kseq) n)
  by_cases h : ∃ m, n ≤ (seqVE13E kseq m).length
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _)).mpr fun h' ↦ absurd h h']
    obtain ⟨m, hm⟩ := h
    obtain ⟨u, hu_suf, hu_len⟩ := exists_suffix_of_le_length hm
    have hu_ne : u ≠ [] := fun hnil ↦ by rw [hnil, List.length_nil] at hu_len; omega
    have hm_ne : seqVE13E kseq m ≠ [] := fun hnil ↦ by
      rw [hnil, List.length_nil] at hm; omega
    have hord := (lem_e13e_ordered kseq).2.2.1 m
    rcases hord with hnil | ⟨hvm_rs, hvm_t1⟩
    · exact absurd hnil hm_ne
    · have hu_rs : (gaussLangE13E kseq).IsRightSpecial u :=
        isRightSpecial_suffix_of_ne_nil hu_ne hu_suf hvm_rs
      have hu_t1 : IsType1E13E u := isType1_suffix_of_ne_nil hu_ne hu_suf hvm_t1
      have hu_mem : u ∈ S := by
        rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_languageFinset_iff]
        exact ⟨⟨rightSpecial_gaussLangE13E_mem_of_rs hu_rs, hu_len⟩, hu_rs, hu_t1⟩
      have huniq : S = {u} := by
        ext w; rw [Finset.mem_singleton]
        refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hu_mem⟩
        rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_languageFinset_iff] at hw
        obtain ⟨⟨_, hw_len⟩, hw_rs, hw_t1⟩ := hw
        obtain ⟨m', hm'⟩ := (lem_e13e_complete kseq hw_rs).1 hw_t1
        have hM1 := (lem_e13e_ordered kseq).1 (le_max_left m m')
        have hM2 := (lem_e13e_ordered kseq).1 (le_max_right m m')
        exact suffix_eq_of_length_eq (hm'.trans hM2) (hu_suf.trans hM1) (hw_len.trans hu_len.symm)
      change S.card = 1
      rw [huniq, Finset.card_singleton]
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _)).mpr fun h' ↦ absurd h' h]
    change S.card = 0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_languageFinset_iff] at hw
    obtain ⟨⟨_, hw_len⟩, hw_rs, hw_t1⟩ := hw
    obtain ⟨m, hm⟩ := (lem_e13e_complete kseq hw_rs).1 hw_t1
    exact h ⟨m, hw_len ▸ hm.length_le⟩

private lemma type2_rs_card_eq {kseq : ℕ → ℕ} {n : ℕ} (_hn : 1 ≤ n) :
    (@Finset.filter Word3 (fun w ↦ (gaussLangE13E kseq).IsRightSpecial w ∧ IsType2E13E w)
      (Classical.decPred _) (languageFinset (gaussLangE13E kseq) n)).card =
      @ite _ (∃ m, n ≤ (seqWE13E kseq m).length) (Classical.propDecidable _) 1 0 := by
  let S := @Finset.filter Word3
    (fun w ↦ (gaussLangE13E kseq).IsRightSpecial w ∧ IsType2E13E w)
    (Classical.decPred _) (languageFinset (gaussLangE13E kseq) n)
  by_cases h : ∃ m, n ≤ (seqWE13E kseq m).length
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _)).mpr fun h' ↦ absurd h h']
    obtain ⟨m, hm⟩ := h
    obtain ⟨u, hu_suf, hu_len⟩ := exists_suffix_of_le_length hm
    have hu_ne : u ≠ [] := fun hnil ↦ by rw [hnil, List.length_nil] at hu_len; omega
    have hm_ne : seqWE13E kseq m ≠ [] := fun hnil ↦ by
      rw [hnil, List.length_nil] at hm; omega
    have hord := (lem_e13e_ordered kseq).2.2.2 m
    rcases hord with hnil | ⟨hwm_rs, hwm_t2⟩
    · exact absurd hnil hm_ne
    · have hu_rs : (gaussLangE13E kseq).IsRightSpecial u :=
        isRightSpecial_suffix_of_ne_nil hu_ne hu_suf hwm_rs
      have hu_t2 : IsType2E13E u := isType2_suffix_of_ne_nil hu_ne hu_suf hwm_t2
      have hu_mem : u ∈ S := by
        rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_languageFinset_iff]
        exact ⟨⟨rightSpecial_gaussLangE13E_mem_of_rs hu_rs, hu_len⟩, hu_rs, hu_t2⟩
      have huniq : S = {u} := by
        ext w; rw [Finset.mem_singleton]
        refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hu_mem⟩
        rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_languageFinset_iff] at hw
        obtain ⟨⟨_, hw_len⟩, hw_rs, hw_t2⟩ := hw
        obtain ⟨m', hm'⟩ := (lem_e13e_complete kseq hw_rs).2 hw_t2
        have hM1 := (lem_e13e_ordered kseq).2.1 (le_max_left m m')
        have hM2 := (lem_e13e_ordered kseq).2.1 (le_max_right m m')
        exact suffix_eq_of_length_eq (hm'.trans hM2) (hu_suf.trans hM1) (hw_len.trans hu_len.symm)
      change S.card = 1
      rw [huniq, Finset.card_singleton]
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _)).mpr fun h' ↦ absurd h' h]
    change S.card = 0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_languageFinset_iff] at hw
    obtain ⟨⟨_, hw_len⟩, hw_rs, hw_t2⟩ := hw
    obtain ⟨m, hm⟩ := (lem_e13e_complete kseq hw_rs).2 hw_t2
    exact h ⟨m, hw_len ▸ hm.length_le⟩

/-- First difference of factor complexity for `gaussLangE13E kseq` at `n ≥ 1`. -/
theorem factorComplexity_gaussLangE13E_succ_sub (kseq : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (factorComplexity (gaussLangE13E kseq) (n + 1) : ℤ) -
        (factorComplexity (gaussLangE13E kseq) n : ℤ) =
      @ite _ (∃ m, n ≤ (seqVE13E kseq m).length) (Classical.propDecidable _) (1 : ℤ) 0 +
        @ite _ (∃ m, n ≤ (seqWE13E kseq m).length) (Classical.propDecidable _) (1 : ℤ) 0 := by
  rw [factorComplexity_succ_sub_eq_right (gaussLangE13E kseq) n]
  have hterm : ∀ w ∈ languageFinset (gaussLangE13E kseq) n,
      (((rightExtensions (gaussLangE13E kseq) w).ncard : ℤ) - 1) =
        @ite _ ((gaussLangE13E kseq).IsRightSpecial w ∧ IsType1E13E w)
          (Classical.propDecidable _) (1 : ℤ) 0 +
        @ite _ ((gaussLangE13E kseq).IsRightSpecial w ∧ IsType2E13E w)
          (Classical.propDecidable _) (1 : ℤ) 0 := by
    intro w hw
    rw [mem_languageFinset_iff] at hw
    have hw_ne : w ≠ [] := fun hnil ↦ by rw [hnil, List.length_nil] at hw; omega
    by_cases hrs : (gaussLangE13E kseq).IsRightSpecial w
    · have hrs0 : (gaussLangSeqE13E kseq 0).IsRightSpecial w := by
        simpa [gaussLangE13E_def] using hrs
      rcases type1_type2_dichotomy_of_ne_nil hw_ne with ht1 | ht2
      · have hnot2 : ¬ IsType2E13E w := fun h2 ↦ not_isType1_and_isType2 ⟨ht1, h2⟩
        have hre := (rightExtensions_gaussLangSeqE13E_eq_of_isRightSpecial hrs0).1 ht1
        have hcard : (rightExtensions (gaussLangE13E kseq) w).ncard = 2 := by
          rw [gaussLangE13E_def, hre, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)]
        rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _)).mpr (fun h ↦ absurd ⟨hrs, ht1⟩ h),
          (@ite_eq_right_iff _ _ (Classical.propDecidable _)).mpr (fun h ↦ absurd h.2 hnot2),
          hcard]
        norm_num
      · have hnot1 : ¬ IsType1E13E w := fun h1 ↦ not_isType1_and_isType2 ⟨h1, ht2⟩
        have hre := (rightExtensions_gaussLangSeqE13E_eq_of_isRightSpecial hrs0).2 ht2
        have hcard : (rightExtensions (gaussLangE13E kseq) w).ncard = 2 := by
          rw [gaussLangE13E_def, hre, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
        rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _)).mpr (fun h ↦ absurd h.2 hnot1),
          (@ite_eq_left_iff _ _ (Classical.propDecidable _)).mpr (fun h ↦ absurd ⟨hrs, ht2⟩ h),
          hcard]
        norm_num
    · have hne : (rightExtensions (gaussLangE13E kseq) w).Nonempty := by
        rw [gaussLangE13E_def]
        exact gaussLangSeqE13E_isRightExtendable kseq 0 w (by simpa [gaussLangE13E_def] using hw.1)
      have hpos : 1 ≤ (rightExtensions (gaussLangE13E kseq) w).ncard := hne.ncard_pos
      have hlt : (rightExtensions (gaussLangE13E kseq) w).ncard < 2 := by
        rw [Language.isRightSpecial_iff] at hrs; omega
      have h1 : (rightExtensions (gaussLangE13E kseq) w).ncard = 1 := by omega
      rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _)).mpr (fun h ↦ absurd h.1 hrs),
        (@ite_eq_right_iff _ _ (Classical.propDecidable _)).mpr (fun h ↦ absurd h.1 hrs), h1]
      norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    @Finset.sum_boole _ _ _ _ (Classical.decPred _),
    @Finset.sum_boole _ _ _ _ (Classical.decPred _)]
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (type1_rs_card_eq (kseq := kseq) hn)
  have h2 := congrArg (Nat.cast : ℕ → ℤ) (type2_rs_card_eq (kseq := kseq) hn)
  push_cast at h1 h2
  convert congrArg₂ (· + ·) h1 h2 using 2

/-- Recursive step formula for `factorComplexity (gaussLangE13E kseq) (n + 1)` when `n ≥ 1`. -/
theorem factorComplexity_gaussLangE13E_succ (kseq : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    factorComplexity (gaussLangE13E kseq) (n + 1) =
      factorComplexity (gaussLangE13E kseq) n +
        @ite _ (∃ m, n ≤ (seqVE13E kseq m).length) (Classical.propDecidable _) 1 0 +
        @ite _ (∃ m, n ≤ (seqWE13E kseq m).length) (Classical.propDecidable _) 1 0 := by
  have h := factorComplexity_gaussLangE13E_succ_sub kseq hn
  split_ifs at h ⊢ <;> omega

private lemma exists_le_length_iff_of_eventually_const {u : ℕ → Word3}
    (hmono : ∀ {m n}, m ≤ n → u m <:+ u n) {N : ℕ} {L : Word3} (hL : ∀ m ≥ N, u m = L)
    (n : ℕ) : (∃ m, n ≤ (u m).length) ↔ n ≤ L.length := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hn ↦ ⟨N, (hL N le_rfl).symm ▸ hn⟩⟩
  by_cases hmN : N ≤ m
  · rwa [hL m hmN] at hm
  · exact hm.trans ((hmono (by omega : m ≤ N)).length_le.trans_eq
      (congrArg List.length (hL N le_rfl)))

private lemma complexity_of_bounded_bounded {p : ℕ → ℕ} (hp0 : p 0 = 1) (hp1 : p 1 = 3)
    {M₁ M₂ : ℕ}
    (hstep : ∀ n, 1 ≤ n → p (n + 1) = p n + (if n ≤ M₁ then 1 else 0) +
      (if n ≤ M₂ then 1 else 0)) :
    let a := min M₁ M₂
    let b := max M₁ M₂
    ∀ n : ℕ, p n = min (2 * n + 1) (min (n + (a + 2)) (a + b + 3)) := by
  intro a b
  have hle_ab : a ≤ b := min_le_max
  have hstep' : ∀ n, 1 ≤ n → p (n + 1) = p n + (if n ≤ a then 1 else 0) +
      (if n ≤ b then 1 else 0) := fun n hn ↦ by
    rw [hstep n hn]
    rcases le_total M₁ M₂ with h | h
    · simp only [a, b, min_eq_left h, max_eq_right h]
    · simp only [a, b, min_eq_right h, max_eq_left h]; omega
  have hp_low : ∀ n, n ≤ a + 1 → p n = 2 * n + 1 := fun n ↦ by
    induction n with
    | zero => intro _; exact hp0
    | succ n ih =>
      intro hn
      cases n with
      | zero => exact hp1
      | succ n =>
        rw [hstep' (n + 1) (by omega), ih (by omega)]
        have ha : n + 1 ≤ a := by omega
        have hb : n + 1 ≤ b := ha.trans hle_ab
        simp [ha, hb]; omega
  have hp_mid : ∀ d, a + 1 + d ≤ b + 1 → p (a + 1 + d) = a + 1 + d + (a + 2) := fun d ↦ by
    induction d with
    | zero => intro _; rw [Nat.add_zero, hp_low (a + 1) le_rfl]; omega
    | succ d ih =>
      intro hd
      rw [show a + 1 + (d + 1) = (a + 1 + d) + 1 by omega, hstep' (a + 1 + d) (by omega),
        ih (by omega)]
      have ha : ¬ a + 1 + d ≤ a := by omega
      have hb : a + 1 + d ≤ b := by omega
      simp [ha, hb]; omega
  have hp_hi : ∀ d, p (b + 1 + d) = a + b + 3 := fun d ↦ by
    induction d with
    | zero =>
      rw [Nat.add_zero, show b + 1 = a + 1 + (b - a) by omega, hp_mid (b - a) (by omega)]
      omega
    | succ d ih =>
      rw [show b + 1 + (d + 1) = (b + 1 + d) + 1 by omega, hstep' (b + 1 + d) (by omega), ih]
      have ha : ¬ b + 1 + d ≤ a := by omega
      have hb : ¬ b + 1 + d ≤ b := by omega
      simp [ha, hb]
  intro n
  rcases le_or_gt n (a + 1) with hn1 | hn1
  · rw [hp_low n hn1]; omega
  · rcases le_or_gt n (b + 1) with hn2 | hn2
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn1.le
      have hn' := hp_mid d (by omega)
      rw [← hd] at hn'; rw [hn']; omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn2.le
      have hn' := hp_hi d
      rw [← hd] at hn'; rw [hn']; omega

private lemma complexity_of_bounded_unbounded {p : ℕ → ℕ} (hp0 : p 0 = 1) (hp1 : p 1 = 3)
    {M : ℕ} (hstep : ∀ n, 1 ≤ n → p (n + 1) = p n + (if n ≤ M then 1 else 0) + 1) :
    ∀ n : ℕ, p n = min (2 * n + 1) (n + (M + 2)) := by
  have hp_low : ∀ n, n ≤ M + 1 → p n = 2 * n + 1 := fun n ↦ by
    induction n with
    | zero => intro _; exact hp0
    | succ n ih =>
      intro hn
      cases n with
      | zero => exact hp1
      | succ n =>
        rw [hstep (n + 1) (by omega), ih (by omega)]
        have hM : n + 1 ≤ M := by omega
        simp [hM]; omega
  have hp_hi : ∀ d, p (M + 1 + d) = (M + 1 + d) + (M + 2) := fun d ↦ by
    induction d with
    | zero => rw [Nat.add_zero, hp_low (M + 1) le_rfl]; omega
    | succ d ih =>
      rw [show M + 1 + (d + 1) = (M + 1 + d) + 1 by omega, hstep (M + 1 + d) (by omega), ih]
      have hM : ¬ M + 1 + d ≤ M := by omega
      simp [hM]; omega
  intro n
  rcases le_or_gt n (M + 1) with hn | hn
  · rw [hp_low n hn]; omega
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn.le
    have hn' := hp_hi d
    rw [← hd] at hn'; rw [hn']; omega

/-- Factor complexity theorem for `T(e, 13, e)` (`th:e-13-e-complexity`, `L2444`):
- Under `(I') ∧ (II')`, `p_L(n) = min (2n + 1) (min (n + c₁) c₂)` for all `n : ℕ`.
- Under `(I')` or `(II')` (not both), `p_L(n) = min (2n + 1) (n + c)` for all `n : ℕ`.
- Under neither `(I')` nor `(II')`, `p_L(n) = 2n + 1` for all `n : ℕ`. -/
theorem th_e13e_complexity (kseq : ℕ → ℕ) :
    ((CondI' kseq ∧ CondII' kseq) → ∃ c₁ c₂ : ℕ, ∀ n : ℕ,
      factorComplexity (gaussLangE13E kseq) n = min (2 * n + 1) (min (n + c₁) c₂)) ∧
    (((CondI' kseq ∧ ¬ CondII' kseq) ∨ (¬ CondI' kseq ∧ CondII' kseq)) → ∃ c : ℕ, ∀ n : ℕ,
      factorComplexity (gaussLangE13E kseq) n = min (2 * n + 1) (n + c)) ∧
    ((¬ CondI' kseq ∧ ¬ CondII' kseq) → ∀ n : ℕ,
      factorComplexity (gaussLangE13E kseq) n = 2 * n + 1) := by
  classical
  have hp0 := factorComplexity_gaussLangE13E_zero kseq
  have hp1 := factorComplexity_gaussLangE13E_one kseq
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hI', hII'⟩
    obtain ⟨N₁, L₁, hL₁⟩ := (condI'_iff_eventually_const_seqVE13E kseq).1 hI'
    obtain ⟨N₂, L₂, hL₂⟩ := (condII'_iff_eventually_const_seqWE13E kseq).1 hII'
    refine ⟨min L₁.length L₂.length + 2, min L₁.length L₂.length + max L₁.length L₂.length + 3,
      complexity_of_bounded_bounded hp0 hp1 fun n hn ↦ ?_⟩
    rw [factorComplexity_gaussLangE13E_succ kseq hn,
      exists_le_length_iff_of_eventually_const (lem_e13e_ordered kseq).1 hL₁ n,
      exists_le_length_iff_of_eventually_const (lem_e13e_ordered kseq).2.1 hL₂ n]
    split_ifs <;> rfl
  · rintro (⟨hI', hnotII'⟩ | ⟨hnotI', hII'⟩)
    · obtain ⟨N₁, L₁, hL₁⟩ := (condI'_iff_eventually_const_seqVE13E kseq).1 hI'
      refine ⟨L₁.length + 2, complexity_of_bounded_unbounded hp0 hp1 fun n hn ↦ ?_⟩
      rw [factorComplexity_gaussLangE13E_succ kseq hn,
        exists_le_length_iff_of_eventually_const (lem_e13e_ordered kseq).1 hL₁ n,
        ite_eq_left_iff.mpr fun h ↦ absurd (unbounded_length_seqWE13E_of_not_condII' hnotII' n) h]
      split_ifs <;> rfl
    · obtain ⟨N₂, L₂, hL₂⟩ := (condII'_iff_eventually_const_seqWE13E kseq).1 hII'
      refine ⟨L₂.length + 2, complexity_of_bounded_unbounded hp0 hp1 fun n hn ↦ ?_⟩
      rw [factorComplexity_gaussLangE13E_succ kseq hn,
        exists_le_length_iff_of_eventually_const (lem_e13e_ordered kseq).2.1 hL₂ n,
        ite_eq_left_iff.mpr fun h ↦ absurd (unbounded_length_seqVE13E_of_not_condI' hnotI' n) h]
      split_ifs <;> omega
  · rintro ⟨hnotI', hnotII'⟩ n
    induction n with
    | zero => exact hp0
    | succ n ih =>
      cases n with
      | zero => exact hp1
      | succ n =>
        rw [factorComplexity_gaussLangE13E_succ kseq (by omega), ih,
          ite_eq_left_iff.mpr fun h ↦
            absurd (unbounded_length_seqVE13E_of_not_condI' hnotI' (n + 1)) h,
          ite_eq_left_iff.mpr fun h ↦
            absurd (unbounded_length_seqWE13E_of_not_condII' hnotII' (n + 1)) h]
        omega

/-- Combined trichotomy form of `th:e-13-e-complexity` (`L2444`) for `gaussLangE13E kseq`. -/
theorem th_e13e_complexity_trichotomy (kseq : ℕ → ℕ) :
    (∀ n : ℕ, factorComplexity (gaussLangE13E kseq) n = 2 * n + 1) ∨
    (∃ c : ℕ, ∀ n : ℕ, factorComplexity (gaussLangE13E kseq) n = min (2 * n + 1) (n + c)) ∨
    (∃ c₁ c₂ : ℕ, ∀ n : ℕ,
      factorComplexity (gaussLangE13E kseq) n = min (2 * n + 1) (min (n + c₁) c₂)) := by
  have h := th_e13e_complexity kseq
  by_cases hI : CondI' kseq <;> by_cases hII : CondII' kseq
  · exact Or.inr (Or.inr (h.1 ⟨hI, hII⟩))
  · exact Or.inr (Or.inl (h.2.1 (Or.inl ⟨hI, hII⟩)))
  · exact Or.inr (Or.inl (h.2.1 (Or.inr ⟨hI, hII⟩)))
  · exact Or.inl (h.2.2 ⟨hI, hII⟩)

/-! ### 4. Equivalence Class Theorem `conj:e-13-e` (`L2138`) and Finite-Zeros Boundary -/

/-- Theorem `conj:e-13-e` (`L2138`) under the Gauss coding sequence condition (`L2436`):
for any triple `t` among the 12 conjugates and twins of `(e, 13, e)`, and any coding sequence `seq`
admitting a Gauss representation (`HasInfinitelyManyZeros seq` in the conjugate branch, or
`HasInfinitelyManyZeros (1 - seq)` in the twin-conjugate branch), `p_L(n)` satisfies one of the
three complexity formulas `(a)`, `(b)`, `(c)`. -/
theorem conj_e13e_of_gauss {t : TripTriple} {seq : ℕ → Fin 2}
    (hgauss : ((∃ ρ : Equiv.Perm (Fin 3), t = tripConjugate ρ (1, perm13, 1)) ∧
        HasInfinitelyManyZeros seq) ∨
      ((∃ ρ : Equiv.Perm (Fin 3), t = tripConjugate ρ (tripTwin (1, perm13, 1))) ∧
        HasInfinitelyManyZeros (fun m ↦ 1 - seq m))) :
    let L := codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))
    (∀ n : ℕ, factorComplexity L n = 2 * n + 1) ∨
    (∃ c : ℕ, ∀ n : ℕ, factorComplexity L n = min (2 * n + 1) (n + c)) ∨
    (∃ c₁ c₂ : ℕ, ∀ n : ℕ, factorComplexity L n = min (2 * n + 1) (min (n + c₁) c₂)) := by
  intro L
  rcases hgauss with ⟨⟨ρ, rfl⟩, hseq⟩ | ⟨⟨ρ, rfl⟩, hseq⟩
  · have hfc : ∀ n, factorComplexity L n =
        factorComplexity (gaussLangE13E (gaussSeq seq)) n := fun n ↦ by
      dsimp only [L]
      rw [tripConjugate_apply, ← permLanguage_codingLanguage_trip, factorComplexity_permLanguage,
        codingLanguage_tripE13E_eq_gaussLangE13E hseq]
    rcases th_e13e_complexity_trichotomy (gaussSeq seq) with h | ⟨c, h⟩ | ⟨c₁, c₂, h⟩
    · exact Or.inl fun n ↦ (hfc n).trans (h n)
    · exact Or.inr (Or.inl ⟨c, fun n ↦ (hfc n).trans (h n)⟩)
    · exact Or.inr (Or.inr ⟨c₁, c₂, fun n ↦ (hfc n).trans (h n)⟩)
  · have hfc : ∀ n, factorComplexity L n =
        factorComplexity (gaussLangE13E (gaussSeq (fun m ↦ 1 - seq m))) n := fun n ↦ by
      dsimp only [L]
      rw [tripConjugate_apply, tripTwin_apply, ← permLanguage_codingLanguage_trip,
        factorComplexity_permLanguage]
      have h1sub : ∀ m, seq m = 1 - (1 - seq m) := fun m ↦ by
        rcases fin2_cases (seq m) with hm | hm <;> simp [hm]
      rw [show (fun m ↦ tripSubst (1 * perm13) (perm12 * 1) (perm12 * perm13) (seq m)) =
          fun m ↦ tripSubst (1 * perm13) (perm12 * 1) (perm12 * perm13) (1 - (1 - seq m)) from
        funext fun m ↦ by rw [← h1sub m],
        ← revLanguage_codingLanguage_trip, factorComplexity_revLanguage,
        codingLanguage_tripE13E_eq_gaussLangE13E hseq]
    rcases th_e13e_complexity_trichotomy (gaussSeq (fun m ↦ 1 - seq m)) with
      h | ⟨c, h⟩ | ⟨c₁, c₂, h⟩
    · exact Or.inl fun n ↦ (hfc n).trans (h n)
    · exact Or.inr (Or.inl ⟨c, fun n ↦ (hfc n).trans (h n)⟩)
    · exact Or.inr (Or.inr ⟨c₁, c₂, fun n ↦ (hfc n).trans (h n)⟩)

/-- Equivalence-class formulation of `conj:e-13-e` (`L2138`) indexed directly by
`TripEquiv (1, perm13, 1) t`: whenever `seq` has infinitely many `0`s (for conjugates of
`(e, 13, e)`) or infinitely many `1`s (for twin conjugates), the factor complexity of
`codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))` satisfies `(a)`, `(b)`, or `(c)`. -/
theorem conj_e13e_of_tripEquiv {t : TripTriple} (ht : TripEquiv (1, perm13, 1) t)
    {seq : ℕ → Fin 2}
    (hgauss : (∀ ρ, t = tripConjugate ρ (1, perm13, 1) → HasInfinitelyManyZeros seq) ∧
      (∀ ρ, t = tripConjugate ρ (tripTwin (1, perm13, 1)) →
        HasInfinitelyManyZeros (fun m ↦ 1 - seq m))) :
    let L := codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))
    (∀ n : ℕ, factorComplexity L n = 2 * n + 1) ∨
    (∃ c : ℕ, ∀ n : ℕ, factorComplexity L n = min (2 * n + 1) (n + c)) ∨
    (∃ c₁ c₂ : ℕ, ∀ n : ℕ, factorComplexity L n = min (2 * n + 1) (min (n + c₁) c₂)) := by
  rcases (tripEquiv_iff.1 ht) with ⟨ρ, rfl | rfl⟩
  · exact conj_e13e_of_gauss (Or.inl ⟨⟨ρ, rfl⟩, hgauss.1 ρ rfl⟩)
  · exact conj_e13e_of_gauss (Or.inr ⟨⟨ρ, rfl⟩, hgauss.2 ρ rfl⟩)

private lemma codingSubst_const_one_e13e (m : ℕ) (c : Fin 3) :
    codingSubst (fun _ : ℕ ↦ tripSubst 1 perm13 1 (1 : Fin 2)) m c =
      match c with | 0 => [0] | 1 => [1] | 2 => List.replicate m 0 ++ [2] := by
  have hs1 : tripSubst 1 perm13 1 (1 : Fin 2) = tripSubst1E13E := by
    rw [tripSubst_one, ← tripSubst1E13E_eq_tripSubst1]
  rw [show (fun _ : ℕ ↦ tripSubst 1 perm13 1 (1 : Fin 2)) = fun _ ↦ tripSubst1E13E from
    funext fun _ ↦ hs1]
  induction m generalizing c with
  | zero =>
    rw [codingSubst_zero]
    fin_cases c <;> rfl
  | succ m ih =>
    rw [codingSubst_succ, compSubst_apply]
    fin_cases c
    · simp only [tripSubst1E13E_apply, substWord_singleton]; exact ih 0
    · simp only [tripSubst1E13E_apply, substWord_singleton]; exact ih 1
    · simp only [tripSubst1E13E_apply, substWord_cons, substWord_nil, ih 0, ih 2,
        List.singleton_append, ← List.append_assoc, ← List.replicate_succ, List.append_nil]

private lemma length_two_const_one_e13e_iff (w : Word3) (hw : w.length = 2) :
    w ∈ codingLanguage (fun _ : ℕ ↦ tripSubst 1 perm13 1 (1 : Fin 2)) ↔
      w = [0, 0] ∨ w = [0, 2] := by
  rw [mem_codingLanguage_iff]
  constructor
  · rintro ⟨m, c, p, q, hpq⟩
    rw [codingSubst_const_one_e13e] at hpq
    fin_cases c
    · dsimp only at hpq; have hl := congrArg List.length hpq
      simp only [List.length_append, hw, List.length_cons, List.length_nil] at hl; omega
    · dsimp only at hpq; have hl := congrArg List.length hpq
      simp only [List.length_append, hw, List.length_cons, List.length_nil] at hl; omega
    · dsimp only at hpq
      cases w with
      | nil => simp at hw
      | cons a w' => cases w' with
        | nil => simp at hw
        | cons b w'' =>
          simp only [List.length_cons] at hw
          obtain rfl : w'' = [] := List.eq_nil_of_length_eq_zero (by omega)
          have ha_mem : a ∈ List.replicate m (0 : Fin 3) ++ [2] := by
            rw [← hpq]; simp
          have hb_mem : b ∈ List.replicate m (0 : Fin 3) ++ [2] := by
            rw [← hpq]; simp
          simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at ha_mem hb_mem
          have ha : a = 0 ∨ a = 2 := ha_mem.imp (fun h ↦ h.2) id
          have hb : b = 0 ∨ b = 2 := hb_mem.imp (fun h ↦ h.2) id
          rcases ha with rfl | rfl
          · rcases hb with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · exfalso
            have hidx : p.length + 1 < (List.replicate m (0 : Fin 3) ++ [2]).length := by
              rw [← hpq]; simp
            have hget := congrArg (fun l ↦ l[p.length]?) hpq
            have h1 : (p ++ [2, b] ++ q)[p.length]? = some (2 : Fin 3) := by
              rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
            have h2 : (List.replicate m (0 : Fin 3) ++ [2])[p.length]? = some (0 : Fin 3) := by
              have hpm : p.length < m := by simp at hidx; omega
              rw [List.getElem?_append_left (by simpa), List.getElem?_eq_getElem (by simpa)]
              simp
            rw [h1, h2, Option.some.injEq] at hget
            exact absurd hget (by decide)
  · rintro (rfl | rfl)
    · refine ⟨2, 2, [], [2], ?_⟩; rw [codingSubst_const_one_e13e]; rfl
    · refine ⟨1, 2, [], [], ?_⟩; rw [codingSubst_const_one_e13e]; rfl

/-- Counterexample showing why Theorem `conj:e-13-e` (`L2138`) requires the Gauss coding sequence
hypothesis (`HasInfinitelyManyZeros seq` from `L2436`): for the eventually constant coding
sequence `seq ≡ 1` on `T(e, 13, e)`, `p_L(0) = 1`, `p_L(1) = 3`, and `p_L(2) = 2`, so none of
`(a)`, `(b)`, `(c)` holds (even for `n ≥ 1`). -/
theorem counterexample_conj_e13e_finite_zeros :
    let seq : ℕ → Fin 2 := fun _ ↦ 1
    let L := codingLanguage (fun m ↦ tripSubst 1 perm13 1 (seq m))
    ¬ HasInfinitelyManyZeros seq ∧
      factorComplexity L 0 = 1 ∧
      factorComplexity L 1 = 3 ∧
      factorComplexity L 2 = 2 ∧
      ¬ (∀ n ≥ 1, factorComplexity L n = 2 * n + 1) ∧
      ¬ (∃ c : ℕ, ∀ n ≥ 1, factorComplexity L n = min (2 * n + 1) (n + c)) ∧
      ¬ (∃ c₁ c₂ : ℕ, ∀ n ≥ 1,
        factorComplexity L n = min (2 * n + 1) (min (n + c₁) c₂)) := by
  intro seq L
  have hnot : ¬ HasInfinitelyManyZeros seq := fun h ↦ by
    obtain ⟨n, _, hn⟩ := h 0
    exact absurd hn (by decide)
  have h0 : factorComplexity L 0 = 1 :=
    factorComplexity_zero_of_nil_mem (nil_mem_codingLanguage _)
  have h1 : factorComplexity L 1 = 3 := by
    rw [factorComplexity_def]
    have heq : languageOfLength L 1 = Set.range (fun c : Fin 3 ↦ [c]) := by
      ext w
      simp only [mem_languageOfLength_iff, Set.mem_range]
      constructor
      · rintro ⟨_, hlen⟩
        cases w with
        | nil => simp at hlen
        | cons c w' =>
          simp only [List.length_cons] at hlen
          obtain rfl : w' = [] := List.eq_nil_of_length_eq_zero (by omega)
          exact ⟨c, rfl⟩
      · rintro ⟨c, rfl⟩
        refine ⟨⟨1, c, ?_⟩, rfl⟩
        dsimp only [seq]
        rw [codingSubst_const_one_e13e]
        rcases fin3_cases c with rfl | rfl | rfl
        · exact ⟨[], [], rfl⟩
        · exact ⟨[], [], rfl⟩
        · exact ⟨[0], [], rfl⟩
    rw [heq, Set.ncard_range_of_injective (fun a b h ↦ by simpa using h), Nat.card_fin]
  have h2 : factorComplexity L 2 = 2 := by
    rw [factorComplexity_def]
    have heq : languageOfLength L 2 = {([0, 0] : Word3), [0, 2]} := by
      ext w
      simp only [mem_languageOfLength_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hwL, hw_len⟩; exact (length_two_const_one_e13e_iff w hw_len).1 hwL
      · rintro (rfl | rfl)
        · exact ⟨(length_two_const_one_e13e_iff [0, 0] rfl).2 (Or.inl rfl), rfl⟩
        · exact ⟨(length_two_const_one_e13e_iff [0, 2] rfl).2 (Or.inr rfl), rfl⟩
    rw [heq, Set.ncard_pair (by decide : ([0, 0] : Word3) ≠ [0, 2])]
  refine ⟨hnot, h0, h1, h2, ?_, ?_, ?_⟩
  · intro h; have := h 2 (by omega); rw [h2] at this; omega
  · rintro ⟨c, hc⟩
    have hc1 := hc 1 (by omega)
    have hc2 := hc 2 (by omega)
    rw [h1] at hc1; rw [h2] at hc2; omega
  · rintro ⟨c₁, c₂, hc⟩
    have hc1 := hc 1 (by omega)
    have hc2 := hc 2 (by omega)
    rw [h1] at hc1; rw [h2] at hc2; omega

end Papers.arxiv_2410_02032
