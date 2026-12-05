module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus Albion, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Hans Höngesberg, Christian Krattenthaler, Martin Rubey, "A
   Generalization of Conjugation of Integer Partitions", arXiv:2407.16043,
   https://arxiv.org/abs/2407.16043, DOI: https://doi.org/10.37236/13489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16043.QBinomialIdentity

/-!
# Strictly Increasing Position Tuples and Weak Major Index Lemma (`arXiv:2407.16043`)

Enumerative $q$-binomial identities for strictly increasing row-position tuples and the weak
major index bijection (`rc.tex`).

## Main declarations

- **Strictly increasing position tuples**: `increasingTuplesUpTo`, `sum_increasingTuplesUpTo_pow`,
  `strictIncTuples`, `strictIncTuplesEquivRectBox`, `sum_strictIncTuples_pow`,
  `sum_strictIncTuples_succ_succ_eq_sum_Ico`.
- **Deletion weight vector and weak major index lemma**: `dVec`, `dDotGamma`,
  `sum_dDotGamma_split_of_ge`, `pow_wmajK_mul_sum_dDotGamma`, `pow_wmaj_mul_sum_dDotGamma`,
  `sum_dDotGamma_eq_inv_pow_wmaj_mul_of_isUnit`, `sum_dDotGamma_eq_inv_pow_wmaj_mul`,
  `sum_dDotGamma_eq_zpow_neg_wmaj_mul`, `pow_wmaj_mul_sum_dDotGamma_eq_qBinom`,
  `sum_dDotGamma_eq_zpow_mul_qBinom`.

## Source correspondence

- `\eqref{qbin}` (`rc.tex:940-955`): `strictIncTuples`, `strictIncTuplesEquivRectBox`,
  `sum_strictIncTuples_pow`.
- `\eqref{left}` (`rc.tex:998-1004`): `sum_dDotGamma_split_of_ge`.
- `Lemma \ref{maj}` (`rc.tex:957-1024`): `pow_wmajK_mul_sum_dDotGamma`,
  `pow_wmaj_mul_sum_dDotGamma`, `sum_dDotGamma_eq_zpow_mul_qBinom`.
-/

public section

namespace Papers.arxiv_2407_16043

open QAnalogue

/-! ### Strictly Increasing Tuples -/

section StrictIncTuples

private lemma strictMono_add_sub_le {m : ℕ} {γ : Fin m → ℕ} (hγ : StrictMono γ)
    {i j : Fin m} (hij : i ≤ j) : γ i + ((j : ℕ) - (i : ℕ)) ≤ γ j := by
  obtain ⟨j, hj⟩ := j
  simp only [Fin.le_def] at hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hk_lt : k < m := Nat.lt_of_succ_lt hj
    have hstep : γ ⟨k, hk_lt⟩ < γ ⟨k + 1, hj⟩ :=
      hγ (show (⟨k, hk_lt⟩ : Fin m) < ⟨k + 1, hj⟩ by simp)
    have ih' := ih hk_lt; dsimp only at ih' ⊢; omega

private lemma strictMono_snoc {n : ℕ} {g : Fin n → ℕ} {P : ℕ}
    (hg : StrictMono g) (hP : ∀ i : Fin n, g i < P) :
    StrictMono (Fin.snoc (α := fun _ ↦ ℕ) g P) := by
  intro i₁ i₂ hij; revert i₁ hij
  refine Fin.lastCases
    (Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) fun j₁ _ ↦ by
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hP j₁)
    (fun j₂ ↦ Fin.lastCases (fun h ↦ absurd h (Fin.castSucc_lt_last j₂).not_gt) fun j₁ h ↦ by
      simpa only [Fin.snoc_castSucc] using hg (Fin.castSucc_lt_castSucc_iff.mp h)) i₂

private lemma strictMono_cons {n : ℕ} {a : ℕ} {g : Fin n → ℕ}
    (ha : ∀ i : Fin n, a < g i) (hg : StrictMono g) :
    StrictMono (Fin.cons (α := fun _ ↦ ℕ) a g) := by
  intro i₁ i₂ hij; revert i₁ hij
  refine Fin.cases
    (Fin.cases (fun h ↦ absurd h (lt_irrefl _)) fun _ h ↦ absurd h (Fin.not_lt_zero _))
    (fun j₂ ↦ Fin.cases
      (fun _ ↦ by simpa only [Fin.cons_zero, Fin.cons_succ] using ha j₂)
      (fun j₁ h ↦ by simpa only [Fin.cons_succ] using hg (Fin.succ_lt_succ_iff.mp h))) i₂

private lemma snoc_zero_ge_one {n : ℕ} {g : Fin n → ℕ} {P : ℕ}
    (hg0 : ∀ i : Fin n, 1 ≤ g i) (hP : 1 ≤ P) :
    1 ≤ (Fin.snoc (α := fun _ ↦ ℕ) g P) 0 := by
  cases n with
  | zero => exact hP
  | succ k =>
    change 1 ≤ (Fin.snoc (α := fun _ ↦ ℕ) g P) (0 : Fin (k + 1)).castSucc
    rw [Fin.snoc_castSucc]; exact hg0 0

private lemma le_sum_of_one_le {k : ℕ} {f : Fin k → ℕ} (hf : ∀ i, 1 ≤ f i) : k ≤ ∑ i, f i := by
  calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, f i := Finset.sum_le_sum fun i _ ↦ hf i

private lemma sum_fin_sub_one {k : ℕ} {f : Fin k → ℕ} (hf : ∀ i, 1 ≤ f i) :
    ∑ i : Fin k, (f i - 1) = (∑ i : Fin k, f i) - k := by
  have hadd : ∑ i : Fin k, (f i - 1) + k = ∑ i : Fin k, f i := by
    calc ∑ i : Fin k, (f i - 1) + k = ∑ i : Fin k, (f i - 1) + ∑ _i : Fin k, 1 := by simp
      _ = ∑ i : Fin k, ((f i - 1) + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin k, f i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hf i)
  omega

private lemma sum_fin_add_one_eq_choose_two (n : ℕ) :
    ∑ i : Fin n, ((i : ℕ) + 1) = (n + 1).choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) n]
  simp only [Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one, Nat.choose_two_right]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_one_sub_one]
    have hdiv : m * (m + 1) + 2 * (m + 1) = (m + 2) * (m + 1) := by ring
    have htwo : m * (m + 1) / 2 + (m + 1) = (m * (m + 1) + 2 * (m + 1)) / 2 := by omega
    rw [Nat.mul_comm (m + 1) m, htwo, hdiv, Nat.mul_comm]

/-- The finite set of strictly increasing tuples `1 ≤ γ_0 < ⋯ < γ_{m - 1} ≤ N`. -/
@[expose] def increasingTuplesUpTo (m N : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 N).filter StrictMono

/-- Explicit unfolding of `increasingTuplesUpTo`. -/
lemma increasingTuplesUpTo_def (m N : ℕ) :
    increasingTuplesUpTo m N =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 N).filter StrictMono := rfl

/-- Membership characterization for `increasingTuplesUpTo`. -/
@[simp, grind =] lemma mem_increasingTuplesUpTo_iff {m N : ℕ} {γ : Fin m → ℕ} :
    γ ∈ increasingTuplesUpTo m N ↔ StrictMono γ ∧ ∀ j, 1 ≤ γ j ∧ γ j ≤ N := by
  simp only [increasingTuplesUpTo_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩

/-- When `N < m`, `increasingTuplesUpTo m N` is empty. -/
theorem increasingTuplesUpTo_eq_empty_of_lt {m N : ℕ} (h : N < m) :
    increasingTuplesUpTo m N = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun γ hγ ↦ ?_
  rw [mem_increasingTuplesUpTo_iff] at hγ; have hm : 0 < m := by omega
  have hgap := strictMono_add_sub_le hγ.1
    (show (⟨0, hm⟩ : Fin m) ≤ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ by simp)
  have h0 := (hγ.2 ⟨0, hm⟩).1; have hlast := (hγ.2 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩).2
  dsimp only at hgap; omega

/-- Generating function of `increasingTuplesUpTo m N`:
$\sum_{\gamma \in \mathrm{increasingTuplesUpTo}(m, N)} Q^{|\gamma| - m} =
Q^{\binom{m}{2}} \binom{N}{m}_Q$ over any commutative semiring `A`. -/
theorem sum_increasingTuplesUpTo_pow {A : Type*} [CommSemiring A] (Q : A) (m N : ℕ) :
    ∑ γ ∈ increasingTuplesUpTo m N, Q ^ ((∑ j, γ j) - m) =
      Q ^ (m.choose 2) * qBinom Q N m := by
  by_cases hlt : N < m
  · rw [increasingTuplesUpTo_eq_empty_of_lt hlt, Finset.sum_empty,
      qBinom_eq_zero_of_lt Q hlt, mul_zero]
  · cases m with
    | zero =>
      have huniq : increasingTuplesUpTo 0 N = {Fin.elim0} := by
        ext γ; simp only [mem_increasingTuplesUpTo_iff, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim _ _, fun hγ ↦ by
          subst hγ; exact ⟨fun i _ _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
      simp [huniq]
    | succ n =>
      have hNm : n + 1 ≤ N := by omega
      have hs := sum_strictRectBox_pow Q (n + 1) (N - 1)
      rw [show (N - 1) + 1 = N by omega] at hs; rw [← hs]
      refine Finset.sum_bij (fun γ _ i ↦ γ (Fin.rev i) - 1)
        (fun γ hγ ↦ by
          rw [mem_increasingTuplesUpTo_iff] at hγ; rw [mem_strictRectBox_iff]
          exact ⟨fun i₁ i₂ hij ↦ Nat.sub_lt_sub_right (hγ.2 (Fin.rev i₂)).1
            (hγ.1 (Fin.rev_lt_rev.mpr hij)), fun i ↦ by have := (hγ.2 (Fin.rev i)).2; omega⟩)
        (fun γ₁ hγ₁ γ₂ hγ₂ heq ↦ by
          rw [mem_increasingTuplesUpTo_iff] at hγ₁ hγ₂; ext j
          have hj := congrFun heq (Fin.rev j); simp only [Fin.rev_rev] at hj
          have h1 := (hγ₁.2 j).1; have h2 := (hγ₂.2 j).1; omega)
        (fun f hf ↦ by
          rw [mem_strictRectBox_iff] at hf
          refine ⟨fun j ↦ f (Fin.rev j) + 1, ?_, by ext i; simp [Fin.rev_rev]⟩
          rw [mem_increasingTuplesUpTo_iff]
          exact ⟨fun i₁ i₂ hij ↦ Nat.add_lt_add_right (hf.1 (Fin.rev_lt_rev.mpr hij)) 1,
            fun j ↦ by have := hf.2 (Fin.rev j); omega⟩)
        (fun γ hγ ↦ by
          rw [mem_increasingTuplesUpTo_iff] at hγ; congr 1
          have hrev : ∑ j : Fin (n + 1), γ j = ∑ i : Fin (n + 1), γ (Fin.rev i) :=
            (Equiv.sum_comp Fin.revPerm γ).symm
          rw [hrev]; exact (sum_fin_sub_one fun i ↦ (hγ.2 (Fin.rev i)).1).symm)

/-- The finite set of strictly increasing `m`-tuples `1 ≤ γ_0 < ⋯ < γ_{m - 1} = P` with fixed
final entry `P` (when `0 < m`). -/
@[expose] def strictIncTuples (m P : ℕ) : Finset (Fin m → ℕ) :=
  (increasingTuplesUpTo m P).filter
    fun γ ↦ ∀ h : 0 < m, γ ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = P

/-- Explicit unfolding of `strictIncTuples`. -/
lemma strictIncTuples_def (m P : ℕ) :
    strictIncTuples m P = (increasingTuplesUpTo m P).filter
      fun γ ↦ ∀ h : 0 < m, γ ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = P := rfl

/-- Membership characterization for `strictIncTuples`. -/
@[simp, grind =] lemma mem_strictIncTuples_iff {m P : ℕ} {γ : Fin m → ℕ} :
    γ ∈ strictIncTuples m P ↔
      StrictMono γ ∧ (∀ j, 1 ≤ γ j ∧ γ j ≤ P) ∧
        ∀ h : 0 < m, γ ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = P := by
  simp only [strictIncTuples_def, Finset.mem_filter, mem_increasingTuplesUpTo_iff, and_assoc]

/-- Simplified membership characterization for `strictIncTuples (n + 1) P`. -/
lemma mem_strictIncTuples_succ_iff {n P : ℕ} {γ : Fin (n + 1) → ℕ} :
    γ ∈ strictIncTuples (n + 1) P ↔
      StrictMono γ ∧ 1 ≤ γ 0 ∧ γ (Fin.last n) = P := by
  rw [mem_strictIncTuples_iff]
  refine ⟨fun ⟨hsm, hb, hlast⟩ ↦ ⟨hsm, (hb 0).1, hlast (Nat.succ_pos n)⟩,
    fun ⟨hsm, h0, hlast⟩ ↦ ⟨hsm, fun j ↦ ⟨h0.trans (hsm.monotone (Fin.zero_le j)),
      (hsm.monotone (Fin.le_last j)).trans hlast.le⟩, fun _ ↦ hlast⟩⟩

/-- When `P < m`, `strictIncTuples m P` is empty. -/
theorem strictIncTuples_eq_empty_of_lt {m P : ℕ} (h : P < m) :
    strictIncTuples m P = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun γ hγ ↦ ?_
  have hinc := (Finset.mem_filter.mp (by rwa [← strictIncTuples_def])).1
  rw [increasingTuplesUpTo_eq_empty_of_lt h] at hinc; exact Finset.notMem_empty γ hinc

private lemma snoc_mem_strictIncTuples {n P : ℕ} {g : Fin n → ℕ}
    (hg : StrictMono g) (hg0 : ∀ i : Fin n, 1 ≤ g i) (hP : ∀ i : Fin n, g i < P)
    (hP1 : 1 ≤ P) : Fin.snoc (α := fun _ ↦ ℕ) g P ∈ strictIncTuples (n + 1) P := by
  rw [mem_strictIncTuples_succ_iff]
  exact ⟨strictMono_snoc hg hP, snoc_zero_ge_one hg0 hP1, Fin.snoc_last _ _⟩

/-- Bijection between `strictIncTuples (n + 1) P` and `rectBox n (P - (n + 1))` for
`n + 1 ≤ P`. -/
def strictIncTuplesEquivRectBox {n P : ℕ} (hP : n + 1 ≤ P) :
    strictIncTuples (n + 1) P ≃ rectBox n (P - (n + 1)) where
  toFun γ :=
    have hγ := mem_strictIncTuples_succ_iff.mp γ.2
    ⟨fun i ↦ γ.1 (Fin.rev i).castSucc - (n - (i : ℕ)), by
      rw [mem_rectBox_iff]; refine ⟨fun i₁ i₂ hij ↦ ?_, fun i ↦ ?_⟩
      · have hgap := strictMono_add_sub_le hγ.1
          (Fin.castSucc_le_castSucc_iff.mpr (Fin.rev_le_rev.mpr hij))
        simp only [Fin.val_castSucc, Fin.val_rev] at hgap
        have := i₁.isLt; have := i₂.isLt; have : (i₁ : ℕ) ≤ i₂ := hij
        rw [show n - ((i₁ : ℕ) + 1) - (n - ((i₂ : ℕ) + 1)) = (i₂ : ℕ) - (i₁ : ℕ) by omega] at hgap
        dsimp only; omega
      · have hgap := strictMono_add_sub_le hγ.1 (Fin.le_last (Fin.rev i).castSucc)
        simp only [Fin.val_last, Fin.val_castSucc, Fin.val_rev, hγ.2.2] at hgap
        have := i.isLt; omega⟩
  invFun f :=
    have hf := mem_rectBox_iff.mp f.2
    ⟨Fin.snoc (α := fun _ ↦ ℕ) (fun i : Fin n ↦ f.1 (Fin.rev i) + ((i : ℕ) + 1)) P,
      snoc_mem_strictIncTuples
        (fun i₁ i₂ hij ↦ by
          have := hf.1 (Fin.rev_le_rev.mpr hij.le); have : (i₁ : ℕ) < i₂ := hij; omega)
        (fun _ ↦ Nat.succ_le_succ (Nat.zero_le _))
        (fun i ↦ by have := hf.2 (Fin.rev i); have := i.isLt; omega) (by omega)⟩
  left_inv γ := by
    have hγ := mem_strictIncTuples_succ_iff.mp γ.2; ext j
    refine Fin.lastCases (by simp only [Fin.snoc_last, hγ.2.2]) (fun i ↦ ?_) j
    simp only [Fin.snoc_castSucc, Fin.rev_rev, Fin.val_rev]
    have hgap := strictMono_add_sub_le hγ.1 (Fin.zero_le i.castSucc)
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_castSucc] at hgap
    have := i.isLt; have := hγ.2.1
    rw [show n - (n - ((i : ℕ) + 1)) = (i : ℕ) + 1 by omega]; omega
  right_inv f := by
    ext i; simp only [Fin.snoc_castSucc, Fin.rev_rev, Fin.val_rev]; have := i.isLt
    rw [show n - (i : ℕ) = (n - ((i : ℕ) + 1)) + 1 by omega, Nat.add_sub_cancel]

/-- Forward coordinate evaluation of `strictIncTuplesEquivRectBox`. -/
@[simp, grind =] lemma strictIncTuplesEquivRectBox_apply_coe {n P : ℕ} (hP : n + 1 ≤ P)
    (γ : strictIncTuples (n + 1) P) (i : Fin n) :
    (strictIncTuplesEquivRectBox hP γ : Fin n → ℕ) i =
      (γ : Fin (n + 1) → ℕ) (Fin.rev i).castSucc - (n - (i : ℕ)) := by
  simp only [strictIncTuplesEquivRectBox, Equiv.coe_fn_mk]

/-- Inverse coordinate evaluation of `strictIncTuplesEquivRectBox`. -/
@[simp, grind =] lemma strictIncTuplesEquivRectBox_symm_apply_coe {n P : ℕ} (hP : n + 1 ≤ P)
    (f : rectBox n (P - (n + 1))) :
    ((strictIncTuplesEquivRectBox hP).symm f : Fin (n + 1) → ℕ) =
      Fin.snoc (fun i : Fin n ↦ (f : Fin n → ℕ) (Fin.rev i) + ((i : ℕ) + 1)) P := by
  simp only [strictIncTuplesEquivRectBox, Equiv.coe_fn_symm_mk]

/-- Generating function for `strictIncTuples m P`: for `1 ≤ m` and `m ≤ P`,
$\sum_{\gamma \in \mathrm{strictIncTuples}(m, P)} Q^{|\gamma| - m} =
Q^{\binom{m}{2} + (P - m)} \binom{P - 1}{m - 1}_Q$ over any commutative semiring `A`. -/
theorem sum_strictIncTuples_pow {A : Type*} [CommSemiring A] (Q : A) {m P : ℕ}
    (hm : 1 ≤ m) (hP : m ≤ P) :
    ∑ γ ∈ strictIncTuples m P, Q ^ ((∑ j, γ j) - m) =
      Q ^ (m.choose 2 + (P - m)) * qBinom Q (P - 1) (m - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsum : ∑ γ ∈ strictIncTuples (n + 1) P, Q ^ ((∑ j, γ j) - (n + 1)) =
      ∑ f ∈ rectBox n (P - (n + 1)), Q ^ ((n + 1).choose 2 + (P - (n + 1)) + ∑ i, f i) := by
    refine Finset.sum_bij (fun γ hγ ↦ (strictIncTuplesEquivRectBox hP ⟨γ, hγ⟩).1)
      (fun _ hγ ↦ (strictIncTuplesEquivRectBox hP ⟨_, hγ⟩).2)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val
        ((strictIncTuplesEquivRectBox hP).injective (Subtype.ext heq)))
      (fun f hf ↦ ⟨((strictIncTuplesEquivRectBox hP).symm ⟨f, hf⟩).1,
        ((strictIncTuplesEquivRectBox hP).symm ⟨f, hf⟩).2,
        congrArg Subtype.val ((strictIncTuplesEquivRectBox hP).apply_symm_apply ⟨f, hf⟩)⟩)
      (fun γ hγ ↦ by
        congr 1; let f : Fin n → ℕ := (strictIncTuplesEquivRectBox hP ⟨γ, hγ⟩).1
        have hback : γ = Fin.snoc (fun i : Fin n ↦ f (Fin.rev i) + ((i : ℕ) + 1)) P := by
          have hsym := congrArg Subtype.val
            ((strictIncTuplesEquivRectBox hP).symm_apply_apply ⟨γ, hγ⟩)
          rw [strictIncTuplesEquivRectBox_symm_apply_coe] at hsym; exact hsym.symm
        conv_lhs => rw [hback]
        rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [Finset.sum_add_distrib,
          show (∑ x : Fin n, f (Fin.rev x)) = ∑ x : Fin n, f (Fin.revPerm x) from rfl,
          Equiv.sum_comp Fin.revPerm f, sum_fin_add_one_eq_choose_two]
        change (∑ i, f i + (n + 1).choose 2 + P) - (n + 1) =
          (n + 1).choose 2 + (P - (n + 1)) + ∑ i, f i
        omega)
  simp_rw [pow_add, ← Finset.mul_sum] at hsum
  rw [hsum, sum_rectBox_pow, show n + (P - (n + 1)) = P - 1 by omega, Nat.add_sub_cancel, ← pow_add]

/-- Decomposition of `strictIncTuples (n + 2) P` by the penultimate entry
`Q' = γ (Fin.last n).castSucc` over `Q' ∈ Finset.Ico 1 P`. -/
theorem sum_strictIncTuples_succ_succ_eq_sum_Ico {M : Type*} [AddCommMonoid M] (n P : ℕ)
    (g : (Fin (n + 2) → ℕ) → M) :
    ∑ γ ∈ strictIncTuples (n + 2) P, g γ =
      ∑ Q' ∈ Finset.Ico 1 P, ∑ γ' ∈ strictIncTuples (n + 1) Q', g (Fin.snoc γ' P) := by
  have hbi : strictIncTuples (n + 2) P = (Finset.Ico 1 P).biUnion (fun Q' ↦
      (strictIncTuples (n + 1) Q').image (fun γ' ↦ Fin.snoc (α := fun _ ↦ ℕ) γ' P)) := by
    ext γ; simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image]
    refine ⟨fun hγ ↦ ?_, ?_⟩
    · have hγ' := mem_strictIncTuples_succ_iff.mp hγ
      exact ⟨γ (Fin.last n).castSucc, ⟨hγ'.2.1.trans (hγ'.1.monotone (Fin.zero_le _)),
          by rw [← hγ'.2.2]; exact hγ'.1 (Fin.castSucc_lt_last _)⟩,
        Fin.init γ, mem_strictIncTuples_succ_iff.mpr
          ⟨fun i₁ i₂ hij ↦ hγ'.1 (Fin.castSucc_lt_castSucc_iff.mpr hij), hγ'.2.1, rfl⟩,
        by ext i; refine Fin.lastCases (by simp [hγ'.2.2]) (fun j ↦ by simp [Fin.init]) i⟩
    · rintro ⟨Q', ⟨_, hQP⟩, γ', hγ', rfl⟩; have hγ'' := mem_strictIncTuples_succ_iff.mp hγ'
      exact snoc_mem_strictIncTuples hγ''.1
        (fun i ↦ hγ''.2.1.trans (hγ''.1.monotone (Fin.zero_le i)))
        (fun i ↦ ((hγ''.1.monotone (Fin.le_last i)).trans hγ''.2.2.le).trans_lt hQP) (by omega)
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun Q' _ ↦ Finset.sum_image fun γ₁ _ γ₂ _ heq ↦ by
      ext i; simpa only [Fin.snoc_castSucc] using congrFun heq i.castSucc
  · intro Q₁ _ Q₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; rintro _ h1 h2
    simp only [Finset.mem_image] at h1 h2
    rcases h1 with ⟨γ₁, hγ₁, rfl⟩; rcases h2 with ⟨γ₂, hγ₂, heq⟩
    have hlast := congrFun heq (Fin.last n).castSucc; simp only [Fin.snoc_castSucc] at hlast
    rw [(mem_strictIncTuples_succ_iff.mp hγ₁).2.2,
      (mem_strictIncTuples_succ_iff.mp hγ₂).2.2] at hlast; exact hne hlast.symm

/-- The `0`/`1`-valued deletion weight vector $\mathbf{d}(\boldsymbol{\rho}, \boldsymbol{\gamma})$:
`dVec rem γ j = 0` iff `0 < j`, `rem.getD (j - 1) 0 ≥ rem.getD j 0`, and
`γ j = γ (j - 1) + 1`, and `1` otherwise. -/
@[expose] def dVec {m : ℕ} (rem : List ℕ) (γ : Fin m → ℕ) (j : Fin m) : ℕ :=
  if _h : 0 < (j : ℕ) ∧ rem.getD ((j : ℕ) - 1) 0 ≥ rem.getD (j : ℕ) 0 ∧
      γ j = γ ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ + 1 then 0 else 1

/-- Explicit unfolding of `dVec`. -/
lemma dVec_def {m : ℕ} (rem : List ℕ) (γ : Fin m → ℕ) (j : Fin m) : dVec rem γ j =
    if _h : 0 < (j : ℕ) ∧ rem.getD ((j : ℕ) - 1) 0 ≥ rem.getD (j : ℕ) 0 ∧
        γ j = γ ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ + 1 then 0 else 1 := rfl

/-- Initial coordinate `dVec rem γ 0 = 1`. -/
@[simp, grind =] lemma dVec_zero {n : ℕ} (rem : List ℕ) (γ : Fin (n + 1) → ℕ) :
    dVec rem γ 0 = 1 := by simp [dVec_def]

/-- Successor coordinate of `dVec` (`i : Fin n` inside `Fin (n + 1)`). -/
@[simp, grind =] lemma dVec_succ {n : ℕ} (rem : List ℕ) (γ : Fin (n + 1) → ℕ) (i : Fin n) :
    dVec rem γ i.succ = if rem.getD (i : ℕ) 0 ≥ rem.getD ((i : ℕ) + 1) 0 ∧
      γ i.succ = γ i.castSucc + 1 then 0 else 1 := by
  rw [dVec_def]; simp only [Fin.val_succ, Nat.zero_lt_succ, Nat.add_sub_cancel, true_and]; rfl

/-- Snoc-castSucc invariance of `dVec`. -/
lemma dVec_snoc_castSucc {n : ℕ} (rem : List ℕ) (γ : Fin n → ℕ) (P : ℕ) (i : Fin n) :
    dVec rem (Fin.snoc γ P) i.castSucc = dVec rem γ i := by
  rw [dVec_def, dVec_def]
  by_cases hi : 0 < (i : ℕ)
  · have hsnoc : Fin.snoc (α := fun _ ↦ ℕ) γ P
        ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.castSucc.isLt⟩ =
        γ ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
      rw [show (⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.castSucc.isLt⟩ : Fin (n + 1)) =
        (⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n).castSucc from rfl]
      simp only [Fin.snoc_castSucc]
    simp only [Fin.val_castSucc, hi, true_and, Fin.snoc_castSucc]; rw [hsnoc]
  · simp [hi]

/-- Last coordinate of `dVec` on `Fin.snoc γ P` for `n + 1`. -/
lemma dVec_snoc_last {n : ℕ} (rem : List ℕ) (γ : Fin (n + 1) → ℕ) (P : ℕ) :
    dVec rem (Fin.snoc γ P) (Fin.last (n + 1)) =
      if rem.getD n 0 ≥ rem.getD (n + 1) 0 ∧ P = γ (Fin.last n) + 1 then 0 else 1 := by
  rw [← Fin.succ_last, dVec_succ, Fin.val_last, Fin.succ_last, Fin.snoc_last]
  simp only [Fin.snoc_castSucc]

/-- The deletion-exponent inner product
$\mathbf{d}(\boldsymbol{\rho}, \boldsymbol{\gamma}) \cdot (\boldsymbol{\gamma} - \mathbf{1}) =
\sum_j d_j (\gamma_j - 1)$. -/
@[expose] def dDotGamma {m : ℕ} (rem : List ℕ) (γ : Fin m → ℕ) : ℕ :=
  ∑ j, dVec rem γ j * (γ j - 1)

/-- Explicit unfolding of `dDotGamma`. -/
lemma dDotGamma_def {m : ℕ} (rem : List ℕ) (γ : Fin m → ℕ) :
    dDotGamma rem γ = ∑ j, dVec rem γ j * (γ j - 1) := rfl

/-- Evaluation of `dDotGamma` at length `1`. -/
@[simp, grind =] lemma dDotGamma_fin_one (rem : List ℕ) (γ : Fin 1 → ℕ) :
    dDotGamma rem γ = γ 0 - 1 := by simp [dDotGamma_def]

/-- Snoc decomposition of `dDotGamma` for `Fin (n + 2)`. -/
lemma dDotGamma_snoc {n : ℕ} (rem : List ℕ) (γ : Fin (n + 1) → ℕ) (P : ℕ) :
    dDotGamma rem (Fin.snoc γ P) =
      dDotGamma rem γ +
        (if rem.getD n 0 ≥ rem.getD (n + 1) 0 ∧ P = γ (Fin.last n) + 1 then 0 else 1) *
          (P - 1) := by
  rw [dDotGamma_def, Fin.sum_univ_castSucc]
  simp_rw [Fin.snoc_castSucc, dVec_snoc_castSucc]
  rw [← dDotGamma_def, Fin.snoc_last, dVec_snoc_last]

/-- Splitting the weak-descent inner sum into the non-adjacent case `γ_{m - 1} + 1 < P` and the
adjacent case `γ_{m - 1} = P - 1`. -/
theorem sum_dDotGamma_split_of_ge {A : Type*} [CommSemiring A] (Q : A)
    {rem : List ℕ} {m P : ℕ} (hm : 1 ≤ m) (hge : rem.getD (m - 1) 0 ≥ rem.getD m 0) :
    ∑ γ ∈ strictIncTuples (m + 1) P,
      Q ^ ((∑ j : Fin m, (γ j.castSucc - 1)) + dVec rem γ (Fin.last m) * (P - 1)) =
    (∑ γ ∈ (strictIncTuples (m + 1) P).filter
      (fun γ ↦ γ ⟨m - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm Nat.zero_lt_one)⟩ + 1 < P),
      Q ^ ((∑ j, γ j) - (m + 1))) +
    (∑ γ ∈ strictIncTuples m (P - 1), Q ^ ((∑ j, γ j) - m)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hge' : rem.getD n 0 ≥ rem.getD (n + 1) 0 := by simpa only [Nat.add_sub_cancel] using hge
  have hsplit := Finset.sum_filter_add_sum_filter_not (strictIncTuples (n + 2) P)
    (fun γ ↦ γ (Fin.last n).castSucc + 1 < P)
    (fun γ ↦ Q ^ ((∑ j : Fin (n + 1), (γ j.castSucc - 1)) +
      dVec rem γ (Fin.last (n + 1)) * (P - 1)))
  have hterm1 :
      ∑ γ ∈ (strictIncTuples (n + 2) P).filter (fun γ ↦ γ (Fin.last n).castSucc + 1 < P),
        Q ^ ((∑ j : Fin (n + 1), (γ j.castSucc - 1)) +
          dVec rem γ (Fin.last (n + 1)) * (P - 1)) =
      ∑ γ ∈ (strictIncTuples (n + 2) P).filter
        (fun γ ↦ γ ⟨n + 1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.succ_pos n) Nat.zero_lt_one)⟩ +
          1 < P),
        Q ^ ((∑ j, γ j) - (n + 2)) := by
    refine Finset.sum_congr (by ext γ; rfl) fun γ hγ ↦ ?_
    simp only [Finset.mem_filter] at hγ; have hγ' := mem_strictIncTuples_succ_iff.mp hγ.1
    have hd_last : dVec rem γ (Fin.last (n + 1)) = 1 := by
      rw [← Fin.succ_last, dVec_succ]
      exact ite_eq_right fun h ↦ by
        have hlt : γ (Fin.last n).castSucc + 1 < P := hγ.2
        rw [Fin.succ_last, hγ'.2.2] at h; omega
    have hge1 : ∀ j : Fin (n + 1), 1 ≤ γ j.castSucc := fun j ↦
      hγ'.2.1.trans (hγ'.1.monotone (Fin.zero_le _))
    have hle_sum := le_sum_of_one_le hge1; have hP1 : 1 ≤ P := by have := hγ.2; omega
    congr 1; rw [hd_last, one_mul, sum_fin_sub_one hge1, Fin.sum_univ_castSucc (f := γ), hγ'.2.2]
    omega
  have hterm2 :
      ∑ γ ∈ (strictIncTuples (n + 2) P).filter (fun γ ↦ ¬ γ (Fin.last n).castSucc + 1 < P),
        Q ^ ((∑ j : Fin (n + 1), (γ j.castSucc - 1)) +
          dVec rem γ (Fin.last (n + 1)) * (P - 1)) =
      ∑ γ ∈ strictIncTuples (n + 1) (P - 1), Q ^ ((∑ j, γ j) - (n + 1)) :=
    Finset.sum_bij (fun γ _ ↦ Fin.init γ)
      (fun γ hγ ↦ by
        simp only [Finset.mem_filter, not_lt] at hγ
        have hγ' := mem_strictIncTuples_succ_iff.mp hγ.1
        have hlt_P : γ (Fin.last n).castSucc < P := by
          rw [← hγ'.2.2]; exact hγ'.1 (Fin.castSucc_lt_last _)
        exact mem_strictIncTuples_succ_iff.mpr
          ⟨fun i₁ i₂ hij ↦ hγ'.1 (Fin.castSucc_lt_castSucc_iff.mpr hij),
            hγ'.2.1, by simp [Fin.init]; omega⟩)
      (fun γ₁ hγ₁ γ₂ hγ₂ hinit ↦ by
        simp only [Finset.mem_filter] at hγ₁ hγ₂; ext i
        exact Fin.lastCases (by rw [(mem_strictIncTuples_succ_iff.mp hγ₁.1).2.2,
          (mem_strictIncTuples_succ_iff.mp hγ₂.1).2.2]) (fun j ↦ congrFun hinit j) i)
      (fun γ' hγ' ↦ by
        have hγ'' := mem_strictIncTuples_succ_iff.mp hγ'
        have hPm : n + 1 ≤ P - 1 := by
          have hgap := strictMono_add_sub_le hγ''.1 (Fin.zero_le (Fin.last n))
          simp only [Fin.val_zero, Nat.sub_zero, Fin.val_last, hγ''.2.2] at hgap
          have := hγ''.2.1; omega
        refine ⟨Fin.snoc γ' P, ?_, by ext i; simp [Fin.init]⟩
        simp only [Finset.mem_filter, not_lt]
        exact ⟨snoc_mem_strictIncTuples hγ''.1
          (fun j ↦ hγ''.2.1.trans (hγ''.1.monotone (Fin.zero_le j)))
          (fun j ↦ by
            have := (hγ''.1.monotone (Fin.le_last j)).trans hγ''.2.2.le; omega) (by omega),
          by simp only [Fin.snoc_castSucc, hγ''.2.2]; omega⟩)
      (fun γ hγ ↦ by
        simp only [Finset.mem_filter, not_lt] at hγ
        have hγ' := mem_strictIncTuples_succ_iff.mp hγ.1
        have hlt_P : γ (Fin.last n).castSucc < P := by
          rw [← hγ'.2.2]; exact hγ'.1 (Fin.castSucc_lt_last _)
        have hd_last : dVec rem γ (Fin.last (n + 1)) = 0 := by
          rw [← Fin.succ_last, dVec_succ, Fin.succ_last, hγ'.2.2, Fin.val_last]
          exact ite_eq_left ⟨hge', by omega⟩
        congr 1; rw [hd_last, zero_mul, add_zero, sum_fin_sub_one fun j ↦
          hγ'.2.1.trans (hγ'.1.monotone (Fin.zero_le _))]; rfl)
  rw [← hsplit, hterm1, hterm2]

private lemma pow_mul_split_eq_sum_strictIncTuples {A : Type*} [CommSemiring A] (Q : A)
    (n P : ℕ) :
    Q ^ (n + 1) *
      ((∑ γ ∈ (strictIncTuples (n + 2) P).filter (fun γ ↦ γ (Fin.last n).castSucc + 1 < P),
        Q ^ ((∑ j, γ j) - (n + 2))) +
      (∑ γ ∈ strictIncTuples (n + 1) (P - 1), Q ^ ((∑ j, γ j) - (n + 1)))) =
    ∑ γ ∈ strictIncTuples (n + 2) P, Q ^ ((∑ j, γ j) - (n + 2)) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (strictIncTuples (n + 2) P)
    (fun γ ↦ 2 ≤ γ 0) (fun γ ↦ Q ^ ((∑ j, γ j) - (n + 2)))
  have hcase1 :
      Q ^ (n + 1) *
        ∑ γ ∈ (strictIncTuples (n + 2) P).filter (fun γ ↦ γ (Fin.last n).castSucc + 1 < P),
          Q ^ ((∑ j, γ j) - (n + 2)) =
      ∑ γ ∈ (strictIncTuples (n + 2) P).filter (fun γ ↦ 2 ≤ γ 0),
        Q ^ ((∑ j, γ j) - (n + 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun γ _ ↦ Fin.snoc (fun i : Fin (n + 1) ↦ γ i.castSucc + 1) P)
      (fun γ hγ ↦ by
        simp only [Finset.mem_filter] at hγ ⊢; have hγ' := mem_strictIncTuples_succ_iff.mp hγ.1
        have hlt_P : γ (Fin.last n).castSucc + 1 < P := hγ.2
        refine ⟨snoc_mem_strictIncTuples
          (fun i₁ i₂ hij ↦ Nat.add_lt_add_right (hγ'.1 (Fin.castSucc_lt_castSucc_iff.mpr hij)) 1)
          (fun _ ↦ Nat.succ_le_succ (Nat.zero_le _)) (fun j ↦ by
            have := hγ'.1.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)); omega)
          (by have := hγ'.2.1.trans (hγ'.1.monotone (Fin.zero_le (Fin.last n).castSucc)); omega),
          ?_⟩
        change 2 ≤ (Fin.snoc (α := fun _ ↦ ℕ) (fun i : Fin (n + 1) ↦ γ i.castSucc + 1) P)
          (0 : Fin (n + 1)).castSucc
        rw [Fin.snoc_castSucc, Fin.castSucc_zero]; have := hγ'.2.1; omega)
      (fun γ₁ hγ₁ γ₂ hγ₂ heq ↦ by
        simp only [Finset.mem_filter] at hγ₁ hγ₂; ext i
        exact Fin.lastCases (by rw [(mem_strictIncTuples_succ_iff.mp hγ₁.1).2.2,
          (mem_strictIncTuples_succ_iff.mp hγ₂.1).2.2]) (fun j ↦ by
          have hj := congrFun heq j.castSucc; simp only [Fin.snoc_castSucc] at hj; omega) i)
      (fun η hη ↦ by
        simp only [Finset.mem_filter] at hη; have hη' := mem_strictIncTuples_succ_iff.mp hη.1
        have hge2 : ∀ i : Fin (n + 1), 2 ≤ η i.castSucc := fun i ↦
          hη.2.trans (hη'.1.monotone (Fin.zero_le _))
        refine ⟨Fin.snoc (α := fun _ ↦ ℕ) (fun i : Fin (n + 1) ↦ η i.castSucc - 1) P, ?_,
          funext fun i ↦ Fin.lastCases (by simp [hη'.2.2]) (fun j ↦ by
            simp only [Fin.snoc_castSucc]; have := hge2 j; omega) i⟩
        simp only [Finset.mem_filter]
        refine ⟨snoc_mem_strictIncTuples (fun i₁ i₂ hij ↦ by
            have := hη'.1 (Fin.castSucc_lt_castSucc_iff.mpr hij); have := hge2 i₁; omega)
          (fun i ↦ by have := hge2 i; omega)
          (fun j ↦ by have hlt := hη'.1 (Fin.castSucc_lt_last j); rw [hη'.2.2] at hlt; omega)
          (by have := hge2 0; have hlt := hη'.1 (Fin.castSucc_lt_last 0)
              rw [hη'.2.2] at hlt; omega), ?_⟩
        change (Fin.snoc (α := fun _ ↦ ℕ) (fun i : Fin (n + 1) ↦ η i.castSucc - 1) P)
          (Fin.last n).castSucc + 1 < P
        rw [Fin.snoc_castSucc]
        have hlt := hη'.1 (Fin.castSucc_lt_last (Fin.last n)); rw [hη'.2.2] at hlt
        have := hge2 (Fin.last n); omega)
      (fun γ hγ ↦ by
        simp only [Finset.mem_filter] at hγ; have hγ' := mem_strictIncTuples_succ_iff.mp hγ.1
        have hle_sum := le_sum_of_one_le fun j ↦ hγ'.2.1.trans (hγ'.1.monotone (Fin.zero_le j))
        rw [Fin.sum_univ_castSucc (f := γ), hγ'.2.2] at hle_sum; rw [← pow_add]; congr 1
        rw [Fin.sum_univ_castSucc (f := Fin.snoc (fun i : Fin (n + 1) ↦ γ i.castSucc + 1) P),
          Fin.sum_univ_castSucc (f := γ)]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, hγ'.2.2, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]; omega)
  have hcase2 :
      Q ^ (n + 1) * ∑ γ ∈ strictIncTuples (n + 1) (P - 1), Q ^ ((∑ j, γ j) - (n + 1)) =
      ∑ γ ∈ (strictIncTuples (n + 2) P).filter (fun γ ↦ ¬ 2 ≤ γ 0),
        Q ^ ((∑ j, γ j) - (n + 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun γ _ ↦
        Fin.snoc (α := fun _ ↦ ℕ) (Fin.cons (α := fun _ ↦ ℕ) 1 fun i : Fin n ↦ γ i.castSucc + 1) P)
      (fun γ hγ ↦ by
        have hγ' := mem_strictIncTuples_succ_iff.mp hγ
        have hPm : n + 2 ≤ P := by
          have hgap := strictMono_add_sub_le hγ'.1 (Fin.zero_le (Fin.last n))
          simp only [Fin.val_zero, Nat.sub_zero, Fin.val_last, hγ'.2.2] at hgap
          have := hγ'.2.1; omega
        simp only [Finset.mem_filter, not_le]
        refine ⟨snoc_mem_strictIncTuples
          (strictMono_cons (fun k ↦ by
              have := hγ'.2.1.trans (hγ'.1.monotone (Fin.zero_le k.castSucc)); omega)
            fun i₁ i₂ hij ↦ Nat.add_lt_add_right
              (hγ'.1 (Fin.castSucc_lt_castSucc_iff.mpr hij)) 1)
          (Fin.cases le_rfl fun _ ↦ Nat.succ_le_succ (Nat.zero_le _))
          (Fin.cases (by simp only [Fin.cons_zero]; omega) fun k ↦ by
            simp only [Fin.cons_succ]
            have hlt : γ k.castSucc < γ (Fin.last n) := hγ'.1 (Fin.castSucc_lt_last k)
            rw [hγ'.2.2] at hlt; omega) (by omega), ?_⟩
        change (Fin.snoc (α := fun _ ↦ ℕ)
          (Fin.cons (α := fun _ ↦ ℕ) 1 (fun i : Fin n ↦ γ i.castSucc + 1)) P)
          (0 : Fin (n + 1)).castSucc < 2
        rw [Fin.snoc_castSucc, Fin.cons_zero]; omega)
      (fun γ₁ hγ₁ γ₂ hγ₂ heq ↦ by
        have hγ₁' := mem_strictIncTuples_succ_iff.mp hγ₁
        have hγ₂' := mem_strictIncTuples_succ_iff.mp hγ₂
        ext j; refine Fin.lastCases (by rw [hγ₁'.2.2, hγ₂'.2.2]) (fun i ↦ ?_) j
        have hi := congrFun heq i.succ.castSucc; simp only [Fin.snoc_castSucc, Fin.cons_succ] at hi
        omega)
      (fun η hη ↦ by
        simp only [Finset.mem_filter, not_le] at hη
        have hη' := mem_strictIncTuples_succ_iff.mp hη.1
        have hη0 : η 0 = 1 := by have := hη'.2.1; have := hη.2; omega
        have h0lt : (0 : Fin (n + 2)) < Fin.last (n + 1) := by simp [Fin.lt_def]
        have hP1 : 1 ≤ P := by have hlt := hη'.1 h0lt; rw [hη0, hη'.2.2] at hlt; omega
        have hge2 : ∀ i : Fin n, 2 ≤ η i.succ.castSucc := fun i ↦ by
          have hlt0 := hη'.1 (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_pos i))
          rw [Fin.castSucc_zero, hη0] at hlt0; exact hlt0
        exact ⟨Fin.snoc (α := fun _ ↦ ℕ) (fun i : Fin n ↦ η i.succ.castSucc - 1) (P - 1),
          snoc_mem_strictIncTuples (fun i₁ i₂ hij ↦ by
              have := hη'.1 (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hij))
              have := hge2 i₁; omega) (fun i ↦ by have := hge2 i; omega) (fun j ↦ by
              have hlt := hη'.1 (Fin.castSucc_lt_last j.succ); rw [hη'.2.2] at hlt
              have := hge2 j; omega) (by have hlt := hη'.1 h0lt; rw [hη0, hη'.2.2] at hlt; omega),
          funext fun j ↦ Fin.lastCases (by simp [hη'.2.2]) (fun i ↦ by
            rw [Fin.snoc_castSucc]; refine Fin.cases (by simp [hη0]) (fun k ↦ ?_) i
            simp only [Fin.cons_succ, Fin.snoc_castSucc]; have := hge2 k; omega) j⟩)
      (fun γ hγ ↦ by
        have hγ' := mem_strictIncTuples_succ_iff.mp hγ
        have hP1 : 1 ≤ P := by
          have := hγ'.2.1.trans (hγ'.1.monotone (Fin.zero_le (Fin.last n)))
          rw [hγ'.2.2] at this; omega
        have hle_sum := le_sum_of_one_le fun j ↦ hγ'.2.1.trans (hγ'.1.monotone (Fin.zero_le j))
        rw [← pow_add]; congr 1
        rw [Fin.sum_univ_castSucc (f := Fin.snoc (Fin.cons 1 fun i : Fin n ↦ γ i.castSucc + 1) P),
          Fin.snoc_last]; simp only [Fin.snoc_castSucc]
        rw [Fin.sum_univ_succ (f := Fin.cons 1 fun i : Fin n ↦ γ i.castSucc + 1)]
        simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_fin, smul_eq_mul, mul_one]
        rw [Fin.sum_univ_castSucc (f := γ), hγ'.2.2] at hle_sum ⊢; omega)
  rw [← hsplit, ← hcase1, ← hcase2, mul_add]

private lemma sum_strictIncTuples_succ_split {A : Type*} [CommSemiring A] (Q : A)
    (rem : List ℕ) (k P : ℕ)
    (ih : ∀ P', Q ^ wmajK k rem * ∑ γ' ∈ strictIncTuples (k + 1) P', Q ^ dDotGamma rem γ' =
      ∑ γ' ∈ strictIncTuples (k + 1) P', Q ^ ((∑ j, γ' j) - (k + 1))) :
    Q ^ wmajK k rem * ∑ γ ∈ strictIncTuples (k + 2) P, Q ^ dDotGamma rem γ =
      ∑ γ ∈ strictIncTuples (k + 2) P,
        Q ^ ((∑ j : Fin (k + 1), (γ j.castSucc - 1)) +
          dVec rem γ (Fin.last (k + 1)) * (P - 1)) := by
  let g : (Fin (k + 2) → ℕ) → A := fun γ ↦
    Q ^ ((∑ j : Fin (k + 1), (γ j.castSucc - 1)) + dVec rem γ (Fin.last (k + 1)) * (P - 1))
  rw [sum_strictIncTuples_succ_succ_eq_sum_Ico k P (fun γ ↦ Q ^ dDotGamma rem γ), Finset.mul_sum]
  calc
    ∑ Q' ∈ Finset.Ico 1 P, Q ^ wmajK k rem *
        ∑ γ' ∈ strictIncTuples (k + 1) Q', Q ^ dDotGamma rem (Fin.snoc γ' P)
      = ∑ Q' ∈ Finset.Ico 1 P,
          (if rem.getD k 0 ≥ rem.getD (k + 1) 0 ∧ P = Q' + 1 then 1 else Q ^ (P - 1)) *
            (Q ^ wmajK k rem * ∑ γ' ∈ strictIncTuples (k + 1) Q', Q ^ dDotGamma rem γ') :=
          Finset.sum_congr rfl fun Q' _ ↦ by
            rw [Finset.mul_sum]; conv_rhs => rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ' hγ' ↦ ?_
            rw [dDotGamma_snoc, (mem_strictIncTuples_succ_iff.mp hγ').2.2, pow_add]
            split_ifs
            · rw [zero_mul, pow_zero, mul_one, one_mul]
            · rw [one_mul]; ring
    _ = ∑ Q' ∈ Finset.Ico 1 P,
          (if rem.getD k 0 ≥ rem.getD (k + 1) 0 ∧ P = Q' + 1 then 1 else Q ^ (P - 1)) *
            ∑ γ' ∈ strictIncTuples (k + 1) Q', Q ^ ((∑ j, γ' j) - (k + 1)) :=
          Finset.sum_congr rfl fun Q' _ ↦ by rw [ih Q']
    _ = ∑ Q' ∈ Finset.Ico 1 P, ∑ γ' ∈ strictIncTuples (k + 1) Q', g (Fin.snoc γ' P) :=
          Finset.sum_congr rfl fun Q' _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ' hγ' ↦ ?_
            have hγ'' := mem_strictIncTuples_succ_iff.mp hγ'
            have hsum1 : ∑ j : Fin (k + 1), ((Fin.snoc (α := fun _ ↦ ℕ) γ' P) j.castSucc - 1) =
                (∑ j : Fin (k + 1), γ' j) - (k + 1) := by
              simp_rw [Fin.snoc_castSucc]
              exact sum_fin_sub_one fun j ↦ hγ''.2.1.trans (hγ''.1.monotone (Fin.zero_le _))
            dsimp only [g]; rw [hsum1, dVec_snoc_last, hγ''.2.2]
            split_ifs
            · rw [zero_mul, add_zero, one_mul]
            · rw [one_mul, pow_add, mul_comm]
    _ = ∑ γ ∈ strictIncTuples (k + 2) P, g γ :=
          (sum_strictIncTuples_succ_succ_eq_sum_Ico k P g).symm

/-- Generalized weak major index identity over any commutative semiring `A`: for `1 ≤ m` and
`m ≤ rem.length`,
$Q^{\mathrm{wmaj}_{m - 1}(\boldsymbol{\rho})} \sum_{\boldsymbol{\gamma}}
Q^{\mathbf{d}(\boldsymbol{\rho}, \boldsymbol{\gamma}) \cdot (\boldsymbol{\gamma} - \mathbf{1})}
= \sum_{\boldsymbol{\gamma}} Q^{|\boldsymbol{\gamma}| - m}$. -/
theorem pow_wmajK_mul_sum_dDotGamma {A : Type*} [CommSemiring A] (Q : A)
    {rem : List ℕ} {m : ℕ} (hm : 1 ≤ m) (hm_le : m ≤ rem.length) (P : ℕ) :
    Q ^ wmajK (m - 1) rem * ∑ γ ∈ strictIncTuples m P, Q ^ dDotGamma rem γ =
      ∑ γ ∈ strictIncTuples m P, Q ^ ((∑ j, γ j) - m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction n generalizing P with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_self, wmajK_zero, pow_zero, one_mul]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp
  | succ k ih =>
    have hsplit_inner := sum_strictIncTuples_succ_split Q rem k P
      (fun P' ↦ by simpa only [Nat.add_sub_cancel] using ih P' (by omega))
    rw [Nat.add_sub_cancel, wmajK_succ_of_lt (k := k) (rem := rem) (by omega)]
    by_cases hge : rem.getD k 0 ≥ rem.getD (k + 1) 0
    · have hsplit_ge := sum_dDotGamma_split_of_ge Q (P := P) (by omega : 1 ≤ k + 1) hge
      simp only [Nat.add_sub_cancel] at hsplit_ge
      rw [ite_eq_left hge, pow_add, mul_comm (Q ^ wmajK k rem) (Q ^ (k + 1)), mul_assoc,
        hsplit_inner, hsplit_ge]
      convert pow_mul_split_eq_sum_strictIncTuples Q k P; simp
    · rw [ite_eq_right hge, add_zero, hsplit_inner]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hγ' := mem_strictIncTuples_succ_iff.mp hγ
      have hd_last : dVec rem γ (Fin.last (k + 1)) = 1 := by
        rw [← Fin.succ_last, dVec_succ, Fin.val_last]; exact ite_eq_right fun h ↦ hge h.1
      have hge1 : ∀ j : Fin (k + 1), 1 ≤ γ j.castSucc := fun j ↦
        hγ'.2.1.trans (hγ'.1.monotone (Fin.zero_le _))
      have hle_sum := le_sum_of_one_le hge1
      have hP1 : 1 ≤ P := by
        have := hγ'.2.1.trans (hγ'.1.monotone (Fin.zero_le (Fin.last (k + 1))))
        rwa [hγ'.2.2] at this
      congr 1; rw [hd_last, one_mul, sum_fin_sub_one hge1, Fin.sum_univ_castSucc (f := γ), hγ'.2.2]
      omega

/-- Denominator-free weak major index identity over any commutative semiring `A`: for `1 ≤ m` and
`rem.length = m`,
$Q^{\mathrm{wmaj}(\boldsymbol{\rho})} \sum_{\boldsymbol{\gamma}}
Q^{\mathbf{d}(\boldsymbol{\rho}, \boldsymbol{\gamma}) \cdot (\boldsymbol{\gamma} - \mathbf{1})}
= \sum_{\boldsymbol{\gamma}} Q^{|\boldsymbol{\gamma}| - m}$. -/
theorem pow_wmaj_mul_sum_dDotGamma {A : Type*} [CommSemiring A] (Q : A)
    {rem : List ℕ} {m : ℕ} (hm : 1 ≤ m) (hlen : rem.length = m) (P : ℕ) :
    Q ^ wmaj rem * ∑ γ ∈ strictIncTuples m P, Q ^ dDotGamma rem γ =
      ∑ γ ∈ strictIncTuples m P, Q ^ ((∑ j, γ j) - m) := by
  have h := pow_wmajK_mul_sum_dDotGamma Q hm hlen.symm.le P
  rwa [show wmajK (m - 1) rem = wmaj rem by rw [← hlen, wmajK_length_sub_one]] at h

/-- Unit version (`Q : Aˣ`) of the weak major index identity over any commutative semiring `A`. -/
theorem sum_dDotGamma_eq_inv_pow_wmaj_mul_of_isUnit {A : Type*} [CommSemiring A] (Q : Aˣ)
    {rem : List ℕ} {m : ℕ} (hm : 1 ≤ m) (hlen : rem.length = m) (P : ℕ) :
    ∑ γ ∈ strictIncTuples m P, (Q : A) ^ dDotGamma rem γ =
      ((Q⁻¹ : Aˣ) : A) ^ wmaj rem * ∑ γ ∈ strictIncTuples m P, (Q : A) ^ ((∑ j, γ j) - m) := by
  have h := congrArg (fun x ↦ ((Q⁻¹ : Aˣ) : A) ^ wmaj rem * x)
    (pow_wmaj_mul_sum_dDotGamma (Q : A) hm hlen P)
  have hinv : ((Q⁻¹ : Aˣ) : A) ^ wmaj rem * (Q : A) ^ wmaj rem = 1 := by
    rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  rwa [← mul_assoc, hinv, one_mul] at h

/-- Field `Q⁻¹ ^ wmaj rem` version of the weak major index identity for `Q ≠ 0`. -/
theorem sum_dDotGamma_eq_inv_pow_wmaj_mul {K : Type*} [Field K] {Q : K} (hQ : Q ≠ 0)
    {rem : List ℕ} {m : ℕ} (hm : 1 ≤ m) (hlen : rem.length = m) (P : ℕ) :
    ∑ γ ∈ strictIncTuples m P, Q ^ dDotGamma rem γ =
      Q⁻¹ ^ wmaj rem * ∑ γ ∈ strictIncTuples m P, Q ^ ((∑ j, γ j) - m) := by
  simpa using sum_dDotGamma_eq_inv_pow_wmaj_mul_of_isUnit (Units.mk0 Q hQ) hm hlen P

/-- Field `zpow` version of the weak major index identity for `Q ≠ 0`. -/
theorem sum_dDotGamma_eq_zpow_neg_wmaj_mul {K : Type*} [Field K] {Q : K} (hQ : Q ≠ 0)
    {rem : List ℕ} {m : ℕ} (hm : 1 ≤ m) (hlen : rem.length = m) (P : ℕ) :
    ∑ γ ∈ strictIncTuples m P, Q ^ dDotGamma rem γ =
      Q ^ (-(wmaj rem : ℤ)) * ∑ γ ∈ strictIncTuples m P, Q ^ ((∑ j, γ j) - m) := by
  rw [sum_dDotGamma_eq_inv_pow_wmaj_mul hQ hm hlen P, zpow_neg, zpow_natCast, inv_pow]

/-- Combined denominator-free evaluation of the weak major index sum and $q$-binomial identity
over any commutative semiring `A`. -/
theorem pow_wmaj_mul_sum_dDotGamma_eq_qBinom {A : Type*} [CommSemiring A] (Q : A)
    {rem : List ℕ} {m P : ℕ} (hm : 1 ≤ m) (hlen : rem.length = m) (hP : m ≤ P) :
    Q ^ wmaj rem * ∑ γ ∈ strictIncTuples m P, Q ^ dDotGamma rem γ =
      Q ^ (m.choose 2 + (P - m)) * qBinom Q (P - 1) (m - 1) := by
  rw [pow_wmaj_mul_sum_dDotGamma Q hm hlen P, sum_strictIncTuples_pow Q hm hP]

/-- Combined field `zpow` evaluation of the weak major index sum and $q$-binomial identity. -/
theorem sum_dDotGamma_eq_zpow_mul_qBinom {K : Type*} [Field K] {Q : K} (hQ : Q ≠ 0)
    {rem : List ℕ} {m P : ℕ} (hm : 1 ≤ m) (hlen : rem.length = m) (hP : m ≤ P) :
    ∑ γ ∈ strictIncTuples m P, Q ^ dDotGamma rem γ =
      Q ^ (-(wmaj rem : ℤ) + (m.choose 2 : ℤ) + ((P - m : ℕ) : ℤ)) * qBinom Q (P - 1) (m - 1) := by
  rw [sum_dDotGamma_eq_zpow_neg_wmaj_mul hQ hm hlen P, sum_strictIncTuples_pow Q hm hP,
    ← zpow_natCast Q (m.choose 2 + (P - m)), ← mul_assoc, ← zpow_add₀ hQ]
  congr 2; push_cast; ring

end StrictIncTuples

end Papers.arxiv_2407_16043
