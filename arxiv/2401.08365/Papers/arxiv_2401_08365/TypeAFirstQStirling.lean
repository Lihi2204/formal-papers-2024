module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Combinatorics of
   q,r-analogues of Stirling numbers of type B", arXiv:2401.08365,
   https://arxiv.org/abs/2401.08365, DOI: https://doi.org/10.1016/j.disc.2025.114876. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08365.TypeAFirstKind
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import all Papers.arxiv_2401_08365.TypeAFirstKind

/-!
# Type A $q$- and $q,r$-Stirling Numbers of the First Kind

This module formalizes the inversion statistic $\mathrm{inv}_A$, the $q$-Stirling numbers
$s_q^A(n, k)$, the $r$-restricted growth words $R_{(i)}^A(n, k, r)$, and the $q,r$-Stirling numbers
$s_q^A(n, k, r)$ of the first kind from Eli Bagno and David Garber, *Combinatorics of
$q,r$-analogues of Stirling numbers of type $B$* (`arXiv:2401.08365`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2401_08365.invA`, `Papers.arxiv_2401_08365.invA_examRGA1Word`,
  `Papers.arxiv_2401_08365.examPushWord`, `Papers.arxiv_2401_08365.invA_examPushWord`:
  $\mathrm{inv}_A$ on `Fin n → ℕ × ℕ` and worked evaluations in $S_9$ and $S_{10}$.
- `Papers.arxiv_2401_08365.qStirlingFirstARec`, `Papers.arxiv_2401_08365.qStirlingFirstA`,
  `Papers.arxiv_2401_08365.qStirlingFirstA_eq_rec`,
  `Papers.arxiv_2401_08365.qStirlingFirstA_one`: $s_q^A(n, k)$, recurrence realization, and
  specialization at $q = 1$.
- `Papers.arxiv_2401_08365.IsTypeARRGWordFirst`,
  `Papers.arxiv_2401_08365.typeARRGWordsFirst`,
  `Papers.arxiv_2401_08365.isTypeARRGWordFirst_phiA_iff`,
  `Papers.arxiv_2401_08365.card_typeARRGWordsFirst`: $r$-RG-words $R_{(i)}^A(n, k, r)$,
  cycle-disjointness under $\Phi^A$, and $|R_{(i)}^A(n, k, r)| = \genfrac{[}{]}{0pt}{}{n}{k}_r$.
- `Papers.arxiv_2401_08365.qrStirlingFirstA`,
  `Papers.arxiv_2401_08365.qrStirlingFirstA_succ_succ_of_le`,
  `Papers.arxiv_2401_08365.qrStirlingFirstA_one`: $s_q^A(n, k, r)$, recurrence, boundary
  evaluations, and specialization at $q = 1$.

## Source correspondence

- `main.tex`, lines 507–593 (Section 4.1.2, and
  `\label{exam-push}`): $\mathrm{inv}_A$, $s_q^A(n, k)$, and worked examples.
- `main.tex`, lines 594–635 (Section 4.1.3,
  `\label{def_RG_kind1_ver_r}` and `\label{recursion q,r version type A}`):
  $R_{(i)}^A(n, k, r)$ and $s_q^A(n, k, r)$.

## Formalization Notes

- In `main.tex`, lines 624–626
  (`\label{recursion q,r version type A}` in `arXiv:2401.08365`), the boundary conditions list
  both $s_q^A(n, k, r) = 0$ for $0 \le k < r$ and $s_q^A(0, k, r) = \delta_{0k}$; when
  $n = k = 0$ and $r \ne 0$, these conflict, and by Definition `\ref{def_RG_kind1_ver_r}`
  (`IsTypeARRGWordFirst`) no word of length $0$ can begin with $(1, 1) \cdots (r, 1)$, so
  $s_q^A(0, 0, r) = 0$ (`qrStirlingFirstA_zero_left_ne`), while $s_q^A(0, k, 0) = \delta_{0k}$
  (`qrStirlingFirstA_zero_left`).
-/

public section

namespace Papers.arxiv_2401_08365

open scoped Finset

/-! ### Lexicographic inversion statistic $\mathrm{inv}_A$ and examples -/

/-- The type $A$ inversion statistic $\mathrm{inv}_A(\omega)$: the number of index pairs $i < j$
with $\omega_j \prec_{\mathrm{lex}} \omega_i$. -/
def invA {n : ℕ} (ω : Fin n → ℕ × ℕ) : ℕ :=
  #{p : Fin n × Fin n | p.1 < p.2 ∧ pairLexLT (ω p.2) (ω p.1)}

/-- Definitional unfolding of `invA`. -/
theorem invA_def {n : ℕ} (ω : Fin n → ℕ × ℕ) :
    invA ω = #{p : Fin n × Fin n | p.1 < p.2 ∧ pairLexLT (ω p.2) (ω p.1)} := by rfl

/-- Evaluation of $\mathrm{inv}_A$ on the $S_9$ RG-word `examRGA1Word`. -/
theorem invA_examRGA1Word : invA examRGA1Word = 12 := by decide

/-- The $S_{10}$ RG-word obtained by inserting $(2, 3)$ at the end of `examRGA1Word` and shifting
subsequent positions in cycle $2$ up by $1$. -/
def examPushWord : Fin 10 → ℕ × ℕ :=
  ![(1, 1), (2, 1), (3, 1), (2, 4), (2, 2), (4, 1), (1, 2), (3, 2), (2, 5), (2, 3)]

/-- Definitional unfolding of `examPushWord`. -/
theorem examPushWord_def :
    examPushWord =
      ![(1, 1), (2, 1), (3, 1), (2, 4), (2, 2), (4, 1), (1, 2), (3, 2), (2, 5), (2, 3)] := by rfl

/-- Membership of `examPushWord` in $R_{(i)}^A(10, 4)$. -/
theorem examPushWord_mem : examPushWord ∈ typeARGWordsFirst 10 4 := by
  rw [mem_typeARGWordsFirst]; decide

/-- Evaluation of $\mathrm{inv}_A$ on `examPushWord`, recording $12 + 5 = 17$ inversions. -/
theorem invA_examPushWord : invA examPushWord = 17 := by decide

/-! ### Recursive $q$-Stirling numbers of the first kind -/

/-- Recursive definition of the type $A$ $q$-Stirling numbers of the first kind $s_q^A(n, k)$
via $s_q^A(n + 1, k + 1) = s_q^A(n, k) + [n]_q \cdot s_q^A(n, k + 1)$ and
$s_q^A(0, k) = \delta_{0k}$. -/
def qStirlingFirstARec {A : Type*} [Semiring A] (q : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    qStirlingFirstARec q n k + QAnalogue.qInt q n * qStirlingFirstARec q n (k + 1)

/-- Definitional unfolding of `qStirlingFirstARec`. -/
theorem qStirlingFirstARec_def {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    qStirlingFirstARec q n k = match n, k with
      | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
      | n + 1, k + 1 =>
        qStirlingFirstARec q n k + QAnalogue.qInt q n * qStirlingFirstARec q n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Boundary value $s_q^A(0, 0) = 1$. -/
@[simp] theorem qStirlingFirstARec_zero_zero {A : Type*} [Semiring A] (q : A) :
    qStirlingFirstARec q 0 0 = 1 := by rfl

/-- Boundary vanishing $s_q^A(0, k + 1) = 0$. -/
@[simp] theorem qStirlingFirstARec_zero_succ {A : Type*} [Semiring A] (q : A) (k : ℕ) :
    qStirlingFirstARec q 0 (k + 1) = 0 := by rfl

/-- Boundary vanishing $s_q^A(n + 1, 0) = 0$. -/
@[simp] theorem qStirlingFirstARec_succ_zero {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    qStirlingFirstARec q (n + 1) 0 = 0 := by rfl

/-- Triangular recurrence $s_q^A(n + 1, k + 1) = s_q^A(n, k) + [n]_q \cdot s_q^A(n, k + 1)$. -/
theorem qStirlingFirstARec_succ_succ {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    qStirlingFirstARec q (n + 1) (k + 1) =
      qStirlingFirstARec q n k + QAnalogue.qInt q n * qStirlingFirstARec q n (k + 1) := by rfl

/-- Vanishing of `qStirlingFirstARec` above the diagonal ($n < k$). -/
theorem qStirlingFirstARec_eq_zero_of_lt {A : Type*} [Semiring A] (q : A) :
    ∀ {n k : ℕ}, n < k → qStirlingFirstARec q n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => qStirlingFirstARec_zero_succ q _
  | _ + 1, 0, h => by omega
  | _ + 1, _ + 1, h => by
    rw [qStirlingFirstARec_succ_succ, qStirlingFirstARec_eq_zero_of_lt q (Nat.lt_of_succ_lt_succ h),
      qStirlingFirstARec_eq_zero_of_lt q (Nat.lt_of_succ_lt h), mul_zero, add_zero]

/-- Combinatorial realization of the type $A$ $q$-Stirling numbers of the first kind as the
generating function $\sum_{\omega \in R_{(i)}^A(n, k)} q^{\mathrm{inv}_A(\omega)}$. -/
def qStirlingFirstA {A : Type*} [Semiring A] (q : A) (n k : ℕ) : A :=
  ∑ ω ∈ typeARGWordsFirst n k, q ^ invA ω

/-- Definitional unfolding of `qStirlingFirstA`. -/
theorem qStirlingFirstA_def {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    qStirlingFirstA q n k = ∑ ω ∈ typeARGWordsFirst n k, q ^ invA ω := by rfl

/-! ### Private insertion and shift machinery -/

private def snocPair {n : ℕ} (τ : Fin n → ℕ × ℕ) (a : ℕ × ℕ) : Fin (n + 1) → ℕ × ℕ := Fin.snoc τ a
private lemma snocPair_castSucc {n : ℕ} (τ : Fin n → ℕ × ℕ) (a : ℕ × ℕ) (i : Fin n) :
    snocPair τ a i.castSucc = τ i := Fin.snoc_castSucc _ _ _
private lemma snocPair_last {n : ℕ} (τ : Fin n → ℕ × ℕ) (a : ℕ × ℕ) :
    snocPair τ a (Fin.last n) = a := Fin.snoc_last _ _
private lemma init_snocPair {n : ℕ} (τ : Fin n → ℕ × ℕ) (a : ℕ × ℕ) :
    Fin.init (snocPair τ a) = τ := Fin.init_snoc _ _
private lemma snocPair_init_self {n : ℕ} (ω : Fin (n + 1) → ℕ × ℕ) :
    snocPair (Fin.init ω) (ω (Fin.last n)) = ω := Fin.snoc_init_self _
private lemma cast_fin_of_ne_last {n : ℕ} {t : Fin (n + 1)} (ht : t ≠ Fin.last n) :
    ∃ i : Fin n, i.castSucc = t :=
  ⟨⟨t.1, Nat.lt_of_le_of_ne (Fin.is_le t) (Fin.val_ne_of_ne ht)⟩, Fin.ext rfl⟩
private def shiftDownPair (p x : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = x.1 ∧ x.2 < p.2 then (p.1, p.2 - 1) else p
private def shiftUpPair (p x : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = x.1 ∧ x.2 ≤ p.2 then (p.1, p.2 + 1) else p
private lemma shiftDownPair_fst (p x : ℕ × ℕ) :
    (shiftDownPair p x).1 = p.1 := by dsimp [shiftDownPair]; split_ifs <;> rfl
private lemma shiftUpPair_fst (p x : ℕ × ℕ) :
    (shiftUpPair p x).1 = p.1 := by dsimp [shiftUpPair]; split_ifs <;> rfl
private lemma shiftUpPair_shiftDownPair {p x : ℕ × ℕ} (hpx : p ≠ x) :
    shiftUpPair (shiftDownPair p x) x = p := by
  rcases p with ⟨a, b⟩; rcases x with ⟨c, d⟩; dsimp [shiftDownPair, shiftUpPair]
  by_cases hac : a = c
  · subst hac; by_cases hdb : d < b
    · simp [hdb, show d ≤ b - 1 by omega]; omega
    · simp [hdb, show ¬ (d ≤ b) from fun _ ↦ hpx (Prod.ext rfl (by omega))]
  · simp [hac]
private lemma shiftDownPair_shiftUpPair (p x : ℕ × ℕ) :
    shiftDownPair (shiftUpPair p x) x = p := by
  rcases p with ⟨a, b⟩; rcases x with ⟨c, d⟩; dsimp [shiftDownPair, shiftUpPair]
  by_cases hac : a = c
  · subst hac; by_cases hdb : d ≤ b
    · simp [hdb, show d < b + 1 by omega]
    · simp [hdb, show ¬ (d < b) by omega]
  · simp [hac]
private lemma pairLexLT_shiftUpPair_iff (p q x : ℕ × ℕ) :
    pairLexLT (shiftUpPair p x) (shiftUpPair q x) ↔ pairLexLT p q := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; rcases x with ⟨u, v⟩
  dsimp [shiftUpPair]; simp only [pairLexLT_iff]; split_ifs <;> dsimp only <;> omega
private lemma pairLexLT_succ_shiftUpPair_iff (p₀ p : ℕ × ℕ) :
    pairLexLT (p₀.1, p₀.2 + 1) (shiftUpPair p (p₀.1, p₀.2 + 1)) ↔ pairLexLT p₀ p := by
  rcases p₀ with ⟨a, b⟩; rcases p with ⟨c, d⟩
  dsimp [shiftUpPair]; simp only [pairLexLT_iff]; split_ifs <;> dsimp only <;> omega
private lemma pairLexLT_of_ne {p q : ℕ × ℕ} (h : p ≠ q) : pairLexLT p q ∨ pairLexLT q p := by
  by_contra hnot; rw [pairLexLT_iff, pairLexLT_iff] at hnot
  exact h (Prod.ext (by omega) (by omega))
private lemma invA_snoc {n : ℕ} (τ : Fin n → ℕ × ℕ) (a : ℕ × ℕ) :
    invA (snocPair τ a) = invA τ + #{i : Fin n | pairLexLT a (τ i)} := by
  rw [invA_def, invA_def]
  let S := Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
    p.1 < p.2 ∧ pairLexLT (snocPair τ a p.2) (snocPair τ a p.1)
  rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun p ↦ p.2 = Fin.last n),
    add_comm]; congr 1
  · symm; refine Finset.card_bij (fun (p : Fin n × Fin n) _ ↦ (p.1.castSucc, p.2.castSucc))
      (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst h))
        (Fin.castSucc_injective _ (congrArg Prod.snd h))) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp ⊢
      exact ⟨⟨Fin.castSucc_lt_castSucc_iff.mpr hp.1, by simpa [snocPair_castSucc] using hp.2⟩,
        Fin.ne_of_lt (Fin.castSucc_lt_last p.2)⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp
      obtain ⟨⟨hlt, hlex⟩, hne⟩ := hp; obtain ⟨j, hj⟩ := cast_fin_of_ne_last hne
      obtain ⟨i, hi⟩ := cast_fin_of_ne_last (t := p.1) fun h ↦ by
        rw [h, ← hj] at hlt; exact absurd hlt (not_lt_of_gt (Fin.castSucc_lt_last j))
      rw [← hi, ← hj] at hlt hlex
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mp hlt,
        by simpa [snocPair_castSucc] using hlex⟩, Prod.ext hi hj⟩
  · symm; refine Finset.card_bij (fun (i : Fin n) _ ↦ (i.castSucc, Fin.last n)) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective _ (congrArg Prod.fst h)) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, S] at hi ⊢
      exact ⟨Fin.castSucc_lt_last i, by simpa [snocPair_castSucc, snocPair_last] using hi⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp
      obtain ⟨⟨hlt, hlex⟩, h2⟩ := hp
      obtain ⟨i, hi⟩ := cast_fin_of_ne_last (t := p.1) fun h ↦ by
        rw [h, h2] at hlt; exact absurd hlt (lt_irrefl _)
      rw [← hi, h2, snocPair_castSucc, snocPair_last] at hlex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlex⟩, Prod.ext hi h2.symm⟩
private lemma sup_filter_lt_last {n : ℕ} (ω : Fin (n + 1) → ℕ × ℕ) :
    (Finset.univ.filter (· < Fin.last n)).sup (fun s ↦ (ω s).1) =
      typeARGWordFirstMax (Fin.init ω) := by
  rw [show Finset.univ.filter (· < Fin.last n) = Finset.univ.image Fin.castSucc from by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun u _ ↦ ⟨u, rfl⟩) s,
      fun ⟨u, hu⟩ ↦ hu ▸ Fin.castSucc_lt_last u⟩, Finset.sup_image, typeARGWordFirstMax_def]; rfl
private lemma typeARGWordFirstMax_snoc {n : ℕ} (τ : Fin n → ℕ × ℕ) (a : ℕ × ℕ) :
    typeARGWordFirstMax (snocPair τ a) = max (typeARGWordFirstMax τ) a.1 := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.image Fin.castSucc) := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact Fin.lastCases (Or.inl rfl) (fun u ↦ Or.inr ⟨u, rfl⟩) s
  rw [typeARGWordFirstMax_def, huniv, Finset.sup_insert, Finset.sup_image, snocPair_last,
    show (Finset.univ : Finset (Fin n)).sup ((fun s ↦ (snocPair τ a s).1) ∘ Fin.castSucc) =
      typeARGWordFirstMax τ from by
        rw [typeARGWordFirstMax_def]; congr 1; funext u; simp [snocPair_castSucc], Nat.max_comm]
private lemma typeARGWordFirstMax_init_cases {n k : ℕ} {ω : Fin (n + 1) → ℕ × ℕ}
    (hω : ω ∈ typeARGWordsFirst (n + 1) (k + 1)) :
    typeARGWordFirstMax (Fin.init ω) = k ∨ typeARGWordFirstMax (Fin.init ω) = k + 1 := by
  obtain ⟨hRG, hmax⟩ := mem_typeARGWordsFirst.mp hω
  have hsplit := (typeARGWordFirstMax_snoc (Fin.init ω) (ω (Fin.last n))).symm
  rw [snocPair_init_self, hmax] at hsplit
  have hlast_le : (ω (Fin.last n)).1 ≤ typeARGWordFirstMax (Fin.init ω) + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show Fin.last 0 = ⟨0, by omega⟩ from Fin.ext rfl, hRG.2.2.1 (by omega)]; omega
    · have hrg := hRG.2.2.2.1 (Fin.last n) (by simpa using hn); rwa [sup_filter_lt_last] at hrg
  omega

private lemma leader_zero_eq_zero {n k : ℕ} {ω : Fin n → ℕ × ℕ}
    (hω : ω ∈ typeARGWordsFirst n k) {lead : Fin k → Fin n}
    (hlead : ∀ c : Fin k, ω (lead c) = (c.1 + 1, 1) ∧
      (∀ s : Fin n, ω s = (c.1 + 1, 1) ↔ s = lead c) ∧
      (∀ s : Fin n, (ω s).1 = c.1 + 1 → lead c ≤ s))
    (hn : 0 < n) (hk : 0 < k) : lead ⟨0, hk⟩ = ⟨0, hn⟩ :=
  (((hlead ⟨0, hk⟩).2.1 ⟨0, hn⟩).mp ((mem_typeARGWordsFirst.mp hω).1.2.2.1 hn)).symm
private lemma image_filter_fst_snoc_ne {n c : ℕ} (f g : Fin n → ℕ × ℕ) (x : ℕ × ℕ)
    (hfst : ∀ i : Fin n, (f i).1 = (g i).1)
    (hfg : ∀ i : Fin n, (g i).1 = c → f i = g i) (hcx : c ≠ x.1) :
    (Finset.univ.filter fun s : Fin (n + 1) ↦ (snocPair f x s).1 = c).image (snocPair f x) =
      (Finset.univ.filter fun i : Fin n ↦ (g i).1 = c).image g ∧
    #{s : Fin (n + 1) | (snocPair f x s).1 = c} = #{i : Fin n | (g i).1 = c} := by
  have hS : (Finset.univ.filter fun s : Fin (n + 1) ↦ (snocPair f x s).1 = c) =
      (Finset.univ.filter fun i : Fin n ↦ (g i).1 = c).image Fin.castSucc := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    induction s using Fin.lastCases with
    | last => simp [snocPair_last, Ne.symm hcx]
    | cast i => rw [snocPair_castSucc, hfst i]; exact ⟨fun h ↦ ⟨i, h, rfl⟩,
        fun ⟨u, hu, heq⟩ ↦ Fin.castSucc_injective _ heq ▸ hu⟩
  refine ⟨?_, by rw [hS, Finset.card_image_of_injective _ (Fin.castSucc_injective _)]⟩
  rw [hS, Finset.image_image]; exact Finset.image_congr fun i hi ↦ by
    rw [Function.comp_apply, snocPair_castSucc, hfg i (Finset.mem_filter.mp hi).2]
private lemma filter_fst_snoc_eq {n c : ℕ} (f g : Fin n → ℕ × ℕ) (x : ℕ × ℕ)
    (hfst : ∀ i : Fin n, (f i).1 = (g i).1) (hcx : c = x.1) :
    (Finset.univ.filter fun s : Fin (n + 1) ↦ (snocPair f x s).1 = c) = insert (Fin.last n)
      ((Finset.univ.filter fun i : Fin n ↦ (g i).1 = c).image Fin.castSucc) ∧
    #{s : Fin (n + 1) | (snocPair f x s).1 = c} = #{i : Fin n | (g i).1 = c} + 1 := by
  have hset : (Finset.univ.filter fun s : Fin (n + 1) ↦ (snocPair f x s).1 = c) = insert
      (Fin.last n) ((Finset.univ.filter fun i : Fin n ↦ (g i).1 = c).image Fin.castSucc) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    induction s using Fin.lastCases with
    | last => simp [snocPair_last, hcx]
    | cast i => rw [snocPair_castSucc, hfst i]; exact ⟨fun h ↦ Or.inr ⟨i, h, rfl⟩, fun h ↦
        h.elim (fun h' ↦ absurd h' (Fin.ne_of_lt (Fin.castSucc_lt_last i)))
          fun ⟨u, hu, heq⟩ ↦ Fin.castSucc_injective _ heq ▸ hu⟩
  have hnot : Fin.last n ∉
      (Finset.univ.filter fun i : Fin n ↦ (g i).1 = c).image Fin.castSucc := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun _ _ ↦ Fin.ne_of_lt (Fin.castSucc_lt_last _)
  exact ⟨hset, by rw [hset, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (Fin.castSucc_injective _)]⟩
private lemma block_snoc_shiftUp {n c₀ : ℕ} (τ : Fin n → ℕ × ℕ) (x : ℕ × ℕ)
    (hblock : (Finset.univ.filter fun i : Fin n ↦ (τ i).1 = c₀).image τ =
      {c₀} ×ˢ Finset.Icc 1 #{i : Fin n | (τ i).1 = c₀})
    (hx : x.1 = c₀ → 1 ≤ x.2 ∧ x.2 ≤ #{i : Fin n | (τ i).1 = c₀} + 1) :
    (Finset.univ.filter fun s : Fin (n + 1) ↦
        (snocPair (fun i ↦ shiftUpPair (τ i) x) x s).1 = c₀).image
      (snocPair (fun i ↦ shiftUpPair (τ i) x) x) = {c₀} ×ˢ Finset.Icc 1
        #{s : Fin (n + 1) | (snocPair (fun i ↦ shiftUpPair (τ i) x) x s).1 = c₀} := by
  by_cases hcx : c₀ = x.1
  · obtain ⟨hx2_1, hx2_L⟩ := hx hcx.symm
    obtain ⟨hS, hcardS⟩ := filter_fst_snoc_eq (c := c₀)
      (fun i ↦ shiftUpPair (τ i) x) τ x (fun i ↦ shiftUpPair_fst _ _) hcx
    rw [hcardS]; ext ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · rintro ⟨s, hs, hse⟩
      have ha := congrArg Prod.fst hse; have hb := congrArg Prod.snd hse; dsimp only at ha hb
      induction s using Fin.lastCases with
      | last => rw [snocPair_last] at ha hb; omega
      | cast i =>
        rw [snocPair_castSucc] at ha hb
        have hi : τ i ∈ ({c₀} : Finset ℕ) ×ˢ Finset.Icc 1 #{u : Fin n | (τ u).1 = c₀} :=
          hblock ▸ Finset.mem_image_of_mem τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hs).2
            rwa [snocPair_castSucc, shiftUpPair_fst] at this⟩)
        rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc] at hi
        dsimp [shiftUpPair] at ha hb; split_ifs at ha hb <;> omega
    · rintro ⟨ha, hb1, hbL⟩; rw [ha]; by_cases hbx : b = x.2
      · exact ⟨Fin.last n, hS ▸ Finset.mem_insert_self _ _,
          by rw [snocPair_last]; exact Prod.ext hcx.symm hbx.symm⟩
      · let b' := if b < x.2 then b else b - 1
        have hmem' : (c₀, b') ∈
            ({c₀} : Finset ℕ) ×ˢ Finset.Icc 1 #{u : Fin n | (τ u).1 = c₀} :=
          Finset.mem_product.mpr ⟨Finset.mem_singleton_self c₀, Finset.mem_Icc.mpr
            (by dsimp [b']; split_ifs <;> exact ⟨by omega, by omega⟩)⟩
        obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp (hblock ▸ hmem')
        refine ⟨i.castSucc, hS ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), ?_⟩
        rw [snocPair_castSucc, hi_eq]; dsimp [shiftUpPair]; by_cases hlt : b < x.2
        · rw [show b' = b from ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt hlt)]
        · rw [show b' = b - 1 from ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcx, by omega⟩ h]; exact Prod.ext rfl (by omega)
  · have ⟨himg, hcard⟩ := image_filter_fst_snoc_ne (c := c₀)
      (fun i ↦ shiftUpPair (τ i) x) τ x (fun i ↦ shiftUpPair_fst _ _) (fun i hi ↦ by
        dsimp [shiftUpPair]; rw [ite_eq_right_iff.mpr fun h ↦ absurd (hi.symm.trans h.1) hcx]) hcx
    rw [himg, hcard]; exact hblock
private lemma block_shiftDown {n c₀ : ℕ} (ω : Fin (n + 1) → ℕ × ℕ) (x : ℕ × ℕ)
    (hx_eq : ω (Fin.last n) = x) (hω_ne_x : ∀ i : Fin n, ω i.castSucc ≠ x)
    (hblockω : (Finset.univ.filter fun s : Fin (n + 1) ↦ (ω s).1 = c₀).image ω =
      {c₀} ×ˢ Finset.Icc 1 #{s : Fin (n + 1) | (ω s).1 = c₀}) :
    (Finset.univ.filter fun i : Fin n ↦
        (shiftDownPair (ω i.castSucc) x).1 = c₀).image (fun i ↦ shiftDownPair (ω i.castSucc) x) =
      {c₀} ×ˢ Finset.Icc 1 #{i : Fin n | (shiftDownPair (ω i.castSucc) x).1 = c₀} := by
  have hsnoc : snocPair (Fin.init ω) x = ω := by rw [← hx_eq, snocPair_init_self]
  by_cases hcx : c₀ = x.1
  · obtain ⟨-, hcardS⟩ := filter_fst_snoc_eq (c := c₀)
      (Fin.init ω) (fun i ↦ shiftDownPair (ω i.castSucc) x) x
      (fun i ↦ (shiftDownPair_fst _ _).symm) hcx
    rw [hsnoc] at hcardS
    have hx_mem : x ∈ ({c₀} : Finset ℕ) ×ˢ
        Finset.Icc 1 (#{i : Fin n | (shiftDownPair (ω i.castSucc) x).1 = c₀} + 1) :=
      hcardS ▸ hblockω ▸ Finset.mem_image.mpr
        ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx_eq, hcx]⟩, hx_eq⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc] at hx_mem; ext ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, hie⟩
      have ha := congrArg Prod.fst hie; have hb := congrArg Prod.snd hie; dsimp only at ha hb
      have hi_mem : ω i.castSucc ∈ ({c₀} : Finset ℕ) ×ˢ
          Finset.Icc 1 (#{u : Fin n | (shiftDownPair (ω u.castSucc) x).1 = c₀} + 1) :=
        hcardS ▸ hblockω ▸ Finset.mem_image_of_mem ω (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by have := (Finset.mem_filter.mp hi).2; rwa [shiftDownPair_fst] at this⟩)
      rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc] at hi_mem
      have hne_x : (ω i.castSucc).2 ≠ x.2 := fun h2 ↦ hω_ne_x i (Prod.ext (hi_mem.1.trans hcx) h2)
      dsimp [shiftDownPair] at ha hb; split_ifs at ha hb with hif
      · have := hif.2; omega
      · have := not_lt.mp fun hlt ↦ hif ⟨hi_mem.1.trans hcx, hlt⟩; omega
    · rintro ⟨ha, hb1, hbSn⟩; rw [ha]; let b' := if b < x.2 then b else b + 1
      have hb'_mem : (c₀, b') ∈
          ({c₀} : Finset ℕ) ×ˢ Finset.Icc 1 #{s : Fin (n + 1) | (ω s).1 = c₀} :=
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self c₀, Finset.mem_Icc.mpr
          (by dsimp [b']; split_ifs <;> exact ⟨by omega, by omega⟩)⟩
      obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (hblockω ▸ hb'_mem)
      obtain ⟨i, hi⟩ := cast_fin_of_ne_last (t := s) fun h ↦ by
        rw [h, hx_eq] at hs; have hs2 := congrArg Prod.snd hs; dsimp [b'] at hs2
        split_ifs at hs2 <;> omega
      rw [← hi] at hs
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [shiftDownPair_fst, hs]⟩, ?_⟩
      dsimp [shiftDownPair]; by_cases hbx : b < x.2
      · rw [show b' = b from ite_eq_left_iff.mpr fun h ↦ absurd hbx h] at hs
        rw [hs, ite_eq_right_iff.mpr fun h ↦ False.elim (by have := h.2; omega)]
      · rw [show b' = b + 1 from ite_eq_right_iff.mpr fun h ↦ absurd h hbx] at hs
        rw [hs, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcx, by omega⟩ h]; exact Prod.ext rfl (by omega)
  · have ⟨himg, hcard⟩ := image_filter_fst_snoc_ne (c := c₀)
      (Fin.init ω) (fun i ↦ shiftDownPair (ω i.castSucc) x) x
      (fun i ↦ (shiftDownPair_fst _ _).symm) (fun i hi ↦ by
        have hi1 : (ω i.castSucc).1 = c₀ := by simpa [shiftDownPair_fst] using hi
        dsimp [shiftDownPair]; change ω i.castSucc = _
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (hi1.symm.trans h.1) hcx]) hcx
    rw [hsnoc] at himg hcard; rw [← himg, ← hcard]; exact hblockω

private def rgInsertLast {n : ℕ} (τ : Fin n → ℕ × ℕ) (k : ℕ) : Fin (n + 1) → ℕ × ℕ :=
  snocPair τ (k + 1, 1)
private lemma rgInsertLast_mem {n k : ℕ} {τ : Fin n → ℕ × ℕ} (hτ : τ ∈ typeARGWordsFirst n k) :
    rgInsertLast τ k ∈ typeARGWordsFirst (n + 1) (k + 1) ∧
      typeARGWordFirstMax (Fin.init (rgInsertLast τ k)) = k := by
  have hmax := (mem_typeARGWordsFirst.mp hτ).2
  have hfst_le : ∀ i : Fin n, 1 ≤ (τ i).1 ∧ (τ i).1 ≤ k := fun i ↦ by
    have hle := Finset.le_sup (f := fun u : Fin n ↦ (τ u).1) (Finset.mem_univ i)
    rw [← typeARGWordFirstMax_def, hmax] at hle
    exact ⟨((mem_typeARGWordsFirst.mp hτ).1.1 i).1, hle⟩
  obtain ⟨lead, hmono, hlead⟩ := exists_leader_strictMono_of_mem_typeARGWordsFirst hτ
  let ω := rgInsertLast τ k
  let lead' : Fin (k + 1) → Fin (n + 1) :=
    Fin.snoc (fun c : Fin k ↦ (lead c).castSucc) (Fin.last n)
  have hmem : ω ∈ typeARGWordsFirst (n + 1) (k + 1) := by
    refine mem_typeARGWordsFirst_of_structure (fun h ↦ by omega) ?_ lead' ?_ ?_ ?_ ?_ ?_
    · intro u; induction u using Fin.lastCases with
      | last => simp [ω, rgInsertLast, snocPair_last]
      | cast i =>
        rw [show ω i.castSucc = τ i from snocPair_castSucc _ _ _]; have := hfst_le i; omega
    · intro a b hab; induction a using Fin.lastCases with
      | last => exact absurd hab (not_lt_of_ge (Fin.le_last b))
      | cast i => induction b using Fin.lastCases with
        | last => dsimp [lead']; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact Fin.castSucc_lt_last _
        | cast j => simpa [lead'] using
            Fin.castSucc_lt_castSucc_iff.mpr (hmono (Fin.castSucc_lt_castSucc_iff.mp hab))
    · intro _ _; rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hk0 : k = 0 := by_contra fun hk ↦
          absurd (lead ⟨0, Nat.pos_of_ne_zero hk⟩).isLt (by omega)
        subst hk0; exact Fin.ext rfl
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · have := hfst_le ⟨0, hn⟩; omega
        · rw [show (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = (⟨0, hk⟩ : Fin k).castSucc
            from Fin.ext rfl]; simp only [lead', Fin.snoc_castSucc]
          exact congrArg Fin.castSucc (leader_zero_eq_zero hτ hlead hn hk)
    · intro c; induction c using Fin.lastCases with
      | last => simp [ω, rgInsertLast, lead', snocPair_last]
      | cast i => simpa [ω, rgInsertLast, lead', snocPair_castSucc] using (hlead i).1
    · intro c s hs; induction c using Fin.lastCases with
      | last => induction s using Fin.lastCases with
        | last => dsimp [lead']; rw [Fin.snoc_last]
        | cast i => rw [show ω i.castSucc = τ i from snocPair_castSucc _ _ _] at hs
                    have := (hfst_le i).2; simp only [Fin.val_last] at hs; omega
      | cast i => induction s using Fin.lastCases with
        | last => simp only [ω, rgInsertLast, snocPair_last, Fin.val_castSucc] at hs
                  have := i.isLt; omega
        | cast j => rw [show ω j.castSucc = τ j from snocPair_castSucc _ _ _] at hs
                    simpa [lead'] using Fin.castSucc_le_castSucc_iff.mpr ((hlead i).2.2 j hs)
    · intro c; induction c using Fin.lastCases with
      | last =>
        have hf : Finset.univ.filter (fun s : Fin (n + 1) ↦ (ω s).1 = k + 1) = {Fin.last n} := by
          ext s; induction s using Fin.lastCases with
          | last => simp [ω, rgInsertLast, snocPair_last]
          | cast i => have hne : (τ i).1 ≠ k + 1 := by have := (hfst_le i).2; omega
                      simp [ω, rgInsertLast, snocPair_castSucc, hne, Fin.castSucc_ne_last]
        change Finset.image ω (Finset.univ.filter fun s ↦ (ω s).1 = k + 1) =
          {k + 1} ×ˢ Finset.Icc 1 #{s : Fin (n + 1) | (ω s).1 = k + 1}
        rw [hf, Finset.image_singleton, Finset.card_singleton]; ext ⟨a, b⟩
        simp [ω, rgInsertLast, snocPair_last]
      | cast i =>
        have ⟨himg, hcard⟩ := image_filter_fst_snoc_ne (c := i.1 + 1) τ τ (k + 1, 1)
          (fun _ ↦ rfl) (fun _ _ ↦ rfl) (by have := i.isLt; omega)
        change (Finset.univ.filter fun s : Fin (n + 1) ↦
            (snocPair τ (k + 1, 1) s).1 = i.1 + 1).image (snocPair τ (k + 1, 1)) =
          {i.1 + 1} ×ˢ Finset.Icc 1 #{s : Fin (n + 1) | (snocPair τ (k + 1, 1) s).1 = i.1 + 1}
        rw [himg, hcard]
        exact image_filter_fst_eq_product_Icc hτ (c := i.1 + 1)
          (by omega) (by have := i.isLt; omega)
  exact ⟨hmem, by simpa [rgInsertLast, init_snocPair] using hmax⟩
private lemma invA_rgInsertLast {n k : ℕ} {τ : Fin n → ℕ × ℕ}
    (hτ : τ ∈ typeARGWordsFirst n k) : invA (rgInsertLast τ k) = invA τ := by
  have hmax := (mem_typeARGWordsFirst.mp hτ).2; rw [rgInsertLast, invA_snoc]
  have hempty : Finset.univ.filter (fun i : Fin n ↦ pairLexLT (k + 1, 1) (τ i)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ ↦ by
      have hle := Finset.le_sup (f := fun u : Fin n ↦ (τ u).1) (Finset.mem_univ i)
      rw [← typeARGWordFirstMax_def, hmax] at hle; rw [pairLexLT_iff]; omega
  rw [hempty, Finset.card_empty, add_zero]
private lemma init_mem_of_max_eq {n k : ℕ} {ω : Fin (n + 1) → ℕ × ℕ}
    (hω : ω ∈ typeARGWordsFirst (n + 1) (k + 1)) (hmax : typeARGWordFirstMax (Fin.init ω) = k) :
    Fin.init ω ∈ typeARGWordsFirst n k ∧ rgInsertLast (Fin.init ω) k = ω := by
  obtain ⟨hRG, hωmax⟩ := mem_typeARGWordsFirst.mp hω
  have hsplit := (typeARGWordFirstMax_snoc (Fin.init ω) (ω (Fin.last n))).symm
  rw [snocPair_init_self, hωmax, hmax] at hsplit
  have hlast1 : (ω (Fin.last n)).1 = k + 1 := by omega
  have hlast2 : (ω (Fin.last n)).2 = 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show Fin.last 0 = ⟨0, by omega⟩ from Fin.ext rfl, hRG.2.2.1 (by omega)]
    · exact hRG.2.2.2.2.1 (Fin.last n) (by simpa using hn)
        (by rw [sup_filter_lt_last, hmax, hlast1])
  have hlast_eq : ω (Fin.last n) = (k + 1, 1) := Prod.ext hlast1 hlast2
  have hinit_le_k : ∀ i : Fin n, (Fin.init ω i).1 ≤ k := fun i ↦ by
    have := Finset.le_sup (f := fun u : Fin n ↦ (Fin.init ω u).1) (Finset.mem_univ i)
    rwa [← typeARGWordFirstMax_def, hmax] at this
  obtain ⟨lead, hmono, hlead⟩ := exists_leader_strictMono_of_mem_typeARGWordsFirst hω
  have hlead_ne : ∀ c : Fin k, lead c.castSucc ≠ Fin.last n := fun c h ↦ by
    have := (hlead c.castSucc).1; rw [h, hlast_eq] at this
    have hf := congrArg Prod.fst this; simp only [Fin.val_castSucc] at hf; have := c.isLt; omega
  choose lead' hlead'_eq using fun c : Fin k ↦ cast_fin_of_ne_last (hlead_ne c)
  refine ⟨mem_typeARGWordsFirst_of_structure (fun hn0 ↦ ?_)
      (fun u ↦ ⟨(hRG.1 u.castSucc).1, hinit_le_k u⟩) lead' ?_ ?_ ?_ ?_ ?_,
    by rw [rgInsertLast, ← hlast_eq, snocPair_init_self]⟩
  · have huniv : (Finset.univ : Finset (Fin n)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun i _ ↦ by have := i.isLt; omega
    rw [← hmax, typeARGWordFirstMax_def, huniv, Finset.sup_empty]; rfl
  · intro a b hab; rw [← Fin.castSucc_lt_castSucc_iff, hlead'_eq a, hlead'_eq b]
    exact hmono (Fin.castSucc_lt_castSucc_iff.mpr hab)
  · intro _ hk; apply Fin.castSucc_injective; rw [hlead'_eq]
    rw [show (⟨0, hk⟩ : Fin k).castSucc = (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) from Fin.ext rfl]
    exact (leader_zero_eq_zero hω hlead (Nat.zero_lt_succ n) (Nat.zero_lt_succ k)).trans
      (Fin.ext rfl)
  · intro c; change ω (lead' c).castSucc = _; rw [hlead'_eq]; exact (hlead c.castSucc).1
  · intro c s hs; rw [← Fin.castSucc_le_castSucc_iff, hlead'_eq c]
    exact (hlead c.castSucc).2.2 s.castSucc hs
  · intro c; have hc := c.isLt
    have hblock := image_filter_fst_eq_product_Icc hω (c := c.1 + 1) (by omega) (by omega)
    have ⟨himg, hcard⟩ := image_filter_fst_snoc_ne (c := c.1 + 1) (Fin.init ω) (Fin.init ω)
      (ω (Fin.last n)) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (by rw [hlast1]; omega)
    rw [snocPair_init_self] at himg hcard; rw [← himg, ← hcard]; exact hblock

private def rgInsertPush {n : ℕ} (τ : Fin n → ℕ × ℕ) (j : Fin n) : Fin (n + 1) → ℕ × ℕ :=
  snocPair (fun i ↦ shiftUpPair (τ i) ((τ j).1, (τ j).2 + 1)) ((τ j).1, (τ j).2 + 1)
private lemma rgInsertPush_mem {n k : ℕ} {τ : Fin n → ℕ × ℕ}
    (hτ : τ ∈ typeARGWordsFirst n (k + 1)) (j : Fin n) :
    rgInsertPush τ j ∈ typeARGWordsFirst (n + 1) (k + 1) ∧
      typeARGWordFirstMax (Fin.init (rgInsertPush τ j)) = k + 1 := by
  obtain ⟨hRG, hmax⟩ := mem_typeARGWordsFirst.mp hτ; let x : ℕ × ℕ := ((τ j).1, (τ j).2 + 1)
  have hfst_le : ∀ i : Fin n, 1 ≤ (τ i).1 ∧ (τ i).1 ≤ k + 1 := fun i ↦ by
    have hle := Finset.le_sup (f := fun u : Fin n ↦ (τ u).1) (Finset.mem_univ i)
    rw [← typeARGWordFirstMax_def, hmax] at hle; exact ⟨(hRG.1 i).1, hle⟩
  obtain ⟨lead, hmono, hlead⟩ := exists_leader_strictMono_of_mem_typeARGWordsFirst hτ
  have hj2 : 1 ≤ (τ j).2 := (hRG.1 j).2.2.1
  have hshift1 : ∀ p : ℕ × ℕ, p.2 = 1 → shiftUpPair p x = p := fun p hp ↦ by
    dsimp [shiftUpPair, x]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by have := h.2; omega)]
  refine ⟨mem_typeARGWordsFirst_of_structure (fun hn0 ↦ by have := j.isLt; omega) ?_
      (fun c ↦ (lead c).castSucc) (fun a b hab ↦ Fin.castSucc_lt_castSucc_iff.mpr (hmono hab))
      (fun _ hk ↦ congrArg Fin.castSucc (leader_zero_eq_zero hτ hlead j.pos hk))
      (fun c ↦ by rw [rgInsertPush, snocPair_castSucc, (hlead c).1, hshift1 _ rfl])
      (fun c s hs ↦ ?_) (fun c ↦ ?_), by
    rw [rgInsertPush, init_snocPair, typeARGWordFirstMax_def]
    simp only [shiftUpPair_fst]; exact hmax⟩
  · intro u; induction u using Fin.lastCases with
    | last => rw [rgInsertPush, snocPair_last]; exact hfst_le j
    | cast i => rw [rgInsertPush, snocPair_castSucc, shiftUpPair_fst]; exact hfst_le i
  · induction s using Fin.lastCases with
    | last => exact Fin.le_last _
    | cast i => rw [rgInsertPush, snocPair_castSucc, shiftUpPair_fst] at hs
                exact Fin.castSucc_le_castSucc_iff.mpr ((hlead c).2.2 i hs)
  · have hc := c.isLt
    have hblockτ := image_filter_fst_eq_product_Icc hτ (c := c.1 + 1) (by omega) (by omega)
    refine block_snoc_shiftUp τ x hblockτ fun hcx ↦ ?_
    have hj_mem : τ j ∈ ({c.1 + 1} : Finset ℕ) ×ˢ Finset.Icc 1 #{u : Fin n | (τ u).1 = c.1 + 1} :=
      hblockτ ▸ Finset.mem_image_of_mem τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩)
    rw [Finset.mem_product, Finset.mem_Icc] at hj_mem; dsimp only [x]; omega
private lemma invA_rgInsertPush {n : ℕ} (τ : Fin n → ℕ × ℕ) (j : Fin n) :
    invA (rgInsertPush τ j) = invA τ + #{i : Fin n | pairLexLT (τ j) (τ i)} := by
  rw [rgInsertPush, invA_snoc]; congr 1
  · rw [invA_def, invA_def]; congr 1; ext ⟨i₁, i₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairLexLT_shiftUpPair_iff]
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairLexLT_succ_shiftUpPair_iff]
private lemma sum_q_pow_rankLT {A : Type*} [Semiring A] (q : A) {n : ℕ}
    {τ : Fin n → ℕ × ℕ} (hinj : Function.Injective τ) :
    ∑ j : Fin n, q ^ #{i : Fin n | pairLexLT (τ j) (τ i)} = QAnalogue.qInt q n := by
  rw [QAnalogue.qInt_def]; let rk : Fin n → ℕ := fun j ↦ #{i : Fin n | pairLexLT (τ j) (τ i)}
  have hrk_lt : ∀ j : Fin n, rk j < n := fun j ↦ by
    have hcard := Finset.card_le_card
      (s := Finset.univ.filter fun i : Fin n ↦ pairLexLT (τ j) (τ i)) (t := Finset.univ.erase j)
      fun i hi ↦ Finset.mem_erase.mpr
        ⟨fun heq ↦ pairLexLT_irrefl (τ j) (heq ▸ (Finset.mem_filter.mp hi).2), Finset.mem_univ i⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at hcard
    have := j.pos; dsimp [rk]; omega
  have hrk_inj : Function.Injective rk := fun j₁ j₂ heq ↦ by_contra fun hne ↦ by
    have hlt_ssub : ∀ u v : Fin n, pairLexLT (τ u) (τ v) →
        (Finset.univ.filter fun i : Fin n ↦ pairLexLT (τ v) (τ i)) ⊂
          Finset.univ.filter fun i : Fin n ↦ pairLexLT (τ u) (τ i) := fun u v huv ↦
      Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        pairLexLT_trans huv (Finset.mem_filter.mp hi).2⟩, fun h ↦ pairLexLT_irrefl (τ v)
        (Finset.mem_filter.mp ((Finset.ext_iff.mp h v).mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩))).2⟩
    rcases pairLexLT_of_ne (fun h ↦ hne (hinj h)) with hlt | hlt
    · exact absurd heq (ne_of_gt (Finset.card_lt_card (hlt_ssub j₁ j₂ hlt)))
    · exact absurd heq (ne_of_lt (Finset.card_lt_card (hlt_ssub j₂ j₁ hlt)))
  have himg : Finset.univ.image rk = Finset.range n := Finset.eq_of_subset_of_card_le
    (fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨j, -, rfl⟩; exact Finset.mem_range.mpr (hrk_lt j))
    (by rw [Finset.card_image_of_injective _ hrk_inj, Finset.card_univ, Fintype.card_fin,
      Finset.card_range])
  change ∑ j : Fin n, q ^ rk j = _; rw [← himg, Finset.sum_image (fun x _ y _ h ↦ hrk_inj h)]
private lemma extract_push_mem {n k : ℕ} {ω : Fin (n + 1) → ℕ × ℕ}
    (hω : ω ∈ typeARGWordsFirst (n + 1) (k + 1))
    (hmax : typeARGWordFirstMax (Fin.init ω) = k + 1) :
    ∃ τ ∈ typeARGWordsFirst n (k + 1), ∃ j : Fin n,
      τ = (fun i : Fin n ↦ shiftDownPair (ω i.castSucc) (ω (Fin.last n))) ∧
      rgInsertPush τ j = ω := by
  obtain ⟨⟨hbnd, hinj, -, -, -, hprev⟩, hωmax⟩ := mem_typeARGWordsFirst.mp hω
  have hn : 0 < n := by_contra fun hn0 ↦ by
    have h0 : n = 0 := by omega
    subst h0; rw [typeARGWordFirstMax_def] at hmax; simp at hmax
  let x : ℕ × ℕ := ω (Fin.last n)
  have hx1_2 : x.1 ≤ k + 1 := by
    have := Finset.le_sup (f := fun s : Fin (n + 1) ↦ (ω s).1) (Finset.mem_univ (Fin.last n))
    rwa [← typeARGWordFirstMax_def, hωmax] at this
  obtain ⟨lead, hmono, hlead⟩ := exists_leader_strictMono_of_mem_typeARGWordsFirst hω
  have hx2 : 2 ≤ x.2 := by
    have hx2_pos : 1 ≤ x.2 := (hbnd (Fin.last n)).2.2.1
    have hne1 : x.2 ≠ 1 := fun hx2_1 ↦ by
      have hx1_1 : 1 ≤ x.1 := (hbnd (Fin.last n)).1; let c : Fin (k + 1) := ⟨x.1 - 1, by omega⟩
      have hlast_eq : Fin.last n = lead c := ((hlead c).2.1 (Fin.last n)).mp
        (Prod.ext (by change x.1 = c.1 + 1; dsimp [c]; omega) hx2_1)
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun u : Fin n ↦ (Fin.init ω u).1)
      have hi_eq : (ω i.castSucc).1 = k + 1 := by
        change (Fin.init ω i).1 = k + 1; rw [← typeARGWordFirstMax_def] at hi; rw [← hi, hmax]
      have hlt : lead c < Fin.last n := lt_of_le_of_lt ((hmono.monotone
        (Fin.le_def.mpr (by dsimp [c]; omega))).trans ((hlead ⟨k, by omega⟩).2.2 i.castSucc hi_eq))
        (Fin.castSucc_lt_last i)
      rw [← hlast_eq] at hlt; exact absurd hlt (lt_irrefl _)
    omega
  obtain ⟨s₀, hs₀⟩ := hprev (Fin.last n) (by simpa using hn)
    (by rw [sup_filter_lt_last, hmax]; exact hx1_2)
  obtain ⟨j, hj⟩ := cast_fin_of_ne_last (t := s₀) fun h ↦ by
    rw [h] at hs₀; have hs := congrArg Prod.snd hs₀; change x.2 = x.2 - 1 at hs; omega
  have hs₀' : ω j.castSucc = (x.1, x.2 - 1) := hj.symm ▸ hs₀
  let τ : Fin n → ℕ × ℕ := fun i ↦ shiftDownPair (ω i.castSucc) x
  have hlead_ne : ∀ c : Fin (k + 1), lead c ≠ Fin.last n := fun c h ↦ by
    have := (hlead c).1; rw [h] at this; have hsnd := congrArg Prod.snd this
    change (ω (Fin.last n)).2 = 1 at hsnd; change 2 ≤ (ω (Fin.last n)).2 at hx2; omega
  choose lead' hlead'_eq using fun c : Fin (k + 1) ↦ cast_fin_of_ne_last (hlead_ne c)
  have hω_ne_x : ∀ i : Fin n, ω i.castSucc ≠ x :=
    fun i h ↦ Fin.ne_of_lt (Fin.castSucc_lt_last i) (hinj h)
  have hτ_mem : τ ∈ typeARGWordsFirst n (k + 1) := by
    refine mem_typeARGWordsFirst_of_structure (fun hn0 ↦ by omega) ?_ lead' ?_ ?_ ?_ ?_ ?_
    · intro i; dsimp [τ]; rw [shiftDownPair_fst]
      have := Finset.le_sup (f := fun u : Fin n ↦ (Fin.init ω u).1) (Finset.mem_univ i)
      rw [← typeARGWordFirstMax_def, hmax] at this; exact ⟨(hbnd i.castSucc).1, this⟩
    · intro a b hab; rw [← Fin.castSucc_lt_castSucc_iff, hlead'_eq a, hlead'_eq b]; exact hmono hab
    · intro _ hk; apply Fin.castSucc_injective; rw [hlead'_eq]
      exact (leader_zero_eq_zero hω hlead (Nat.zero_lt_succ n) hk).trans (Fin.ext rfl)
    · intro c; dsimp [τ]; rw [hlead'_eq, (hlead c).1]; dsimp [shiftDownPair]
      rw [ite_eq_right_iff.mpr fun h ↦ by have := h.2; omega]
    · intro c i hi; dsimp [τ] at hi; rw [shiftDownPair_fst] at hi
      rw [← Fin.castSucc_le_castSucc_iff, hlead'_eq c]; exact (hlead c).2.2 i.castSucc hi
    · intro c; have hc := c.isLt; exact block_shiftDown ω x rfl hω_ne_x
        (image_filter_fst_eq_product_Icc hω (c := c.1 + 1) (by omega) (by omega))
  have hs₀_1 := congrArg Prod.fst hs₀'; have hs₀_2 := congrArg Prod.snd hs₀'
  have hτj : ((τ j).1, (τ j).2 + 1) = x := by
    dsimp [τ, shiftDownPair]; rw [ite_eq_right_iff.mpr fun h ↦ by have := h.2; omega]
    exact Prod.ext hs₀_1 (by omega)
  refine ⟨τ, hτ_mem, j, rfl, funext <| Fin.lastCases (by rw [rgInsertPush, snocPair_last, hτj])
    fun i ↦ by
      rw [rgInsertPush, snocPair_castSucc, hτj, shiftUpPair_shiftDownPair (hω_ne_x i)]⟩
private lemma sum_pow_invA_filter_succ_succ {A : Type*} [Semiring A] (q : A)
    (P : ∀ {m : ℕ}, (Fin m → ℕ × ℕ) → Prop) [∀ {m}, DecidablePred (@P m)] {n k : ℕ}
    (hinit : ∀ {ω : Fin (n + 1) → ℕ × ℕ}, ω ∈ typeARGWordsFirst (n + 1) (k + 1) →
      typeARGWordFirstMax (Fin.init ω) = k → P ω → P (Fin.init ω))
    (hsnoc : ∀ {τ : Fin n → ℕ × ℕ}, τ ∈ typeARGWordsFirst n k → P τ → P (rgInsertLast τ k))
    (hextract : ∀ {ω : Fin (n + 1) → ℕ × ℕ}, ω ∈ typeARGWordsFirst (n + 1) (k + 1) →
      typeARGWordFirstMax (Fin.init ω) = k + 1 → P ω →
      P (fun i : Fin n ↦ shiftDownPair (ω i.castSucc) (ω (Fin.last n))))
    (hpush : ∀ {τ : Fin n → ℕ × ℕ} (j : Fin n), τ ∈ typeARGWordsFirst n (k + 1) →
      P τ → P (rgInsertPush τ j)) :
    ∑ ω ∈ (typeARGWordsFirst (n + 1) (k + 1)).filter P, q ^ invA ω =
      ∑ τ ∈ (typeARGWordsFirst n k).filter P, q ^ invA τ +
        QAnalogue.qInt q n * ∑ τ ∈ (typeARGWordsFirst n (k + 1)).filter P, q ^ invA τ := by
  let S := (typeARGWordsFirst (n + 1) (k + 1)).filter P
  rw [← Finset.sum_filter_add_sum_filter_not S (fun ω ↦ typeARGWordFirstMax (Fin.init ω) = k)]
  congr 1
  · refine Finset.sum_bij (fun ω _ ↦ Fin.init ω) (fun ω hω ↦ ?_) (fun ω₁ hω₁ ω₂ hω₂ heq ↦ ?_)
      (fun τ hτ ↦ ?_) (fun ω hω ↦ ?_)
    · simp only [Finset.mem_filter, S] at hω
      exact Finset.mem_filter.mpr ⟨(init_mem_of_max_eq hω.1.1 hω.2).1, hinit hω.1.1 hω.2 hω.1.2⟩
    · simp only [Finset.mem_filter, S] at hω₁ hω₂
      rw [← (init_mem_of_max_eq hω₁.1.1 hω₁.2).2, ← (init_mem_of_max_eq hω₂.1.1 hω₂.2).2, heq]
    · obtain ⟨hτ_mem, hτP⟩ := Finset.mem_filter.mp hτ; have hres := rgInsertLast_mem hτ_mem
      exact ⟨rgInsertLast τ k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hres.1, hsnoc hτ_mem hτP⟩, hres.2⟩, by rw [rgInsertLast, init_snocPair]⟩
    · simp only [Finset.mem_filter, S] at hω
      rw [← invA_rgInsertLast (init_mem_of_max_eq hω.1.1 hω.2).1,
        (init_mem_of_max_eq hω.1.1 hω.2).2]
  · have hbij : ∑ ω ∈ S.filter (fun ω ↦ ¬ typeARGWordFirstMax (Fin.init ω) = k), q ^ invA ω =
        ∑ x ∈ ((typeARGWordsFirst n (k + 1)).filter P) ×ˢ (Finset.univ : Finset (Fin n)),
          q ^ invA (rgInsertPush x.1 x.2) := by
      symm; refine Finset.sum_bij (fun x _ ↦ rgInsertPush x.1 x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨τ, j⟩ hx
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true] at hx
        have hres := rgInsertPush_mem hx.1 j
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨hres.1, hpush j hx.1 hx.2⟩, by rw [hres.2]; omega⟩
      · rintro ⟨τ₁, j₁⟩ hx₁ ⟨τ₂, j₂⟩ _ heq
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true] at hx₁
        have hlast := congrFun heq (Fin.last n); simp only [rgInsertPush, snocPair_last] at hlast
        have hlast1 := congrArg Prod.fst hlast; have hlast2 := congrArg Prod.snd hlast
        dsimp only at hlast1 hlast2; have hτj : τ₁ j₁ = τ₂ j₂ := Prod.ext hlast1 (by omega)
        let x := ((τ₁ j₁).1, (τ₁ j₁).2 + 1)
        have hτeq : τ₁ = τ₂ := funext fun i ↦ by
          have hi := congrFun heq i.castSucc; simp only [rgInsertPush, snocPair_castSucc] at hi
          change shiftUpPair (τ₁ i) x = shiftUpPair (τ₂ i) ((τ₂ j₂).1, (τ₂ j₂).2 + 1) at hi
          rw [show ((τ₂ j₂).1, (τ₂ j₂).2 + 1) = x from hlast.symm] at hi
          simpa [shiftDownPair_shiftUpPair] using congrArg (shiftDownPair · x) hi
        subst hτeq; exact Prod.ext rfl ((mem_typeARGWordsFirst.mp hx₁.1).1.2.1 hτj)
      · intro ω hω; simp only [Finset.mem_filter, S] at hω
        have hmax : typeARGWordFirstMax (Fin.init ω) = k + 1 :=
          (typeARGWordFirstMax_init_cases hω.1.1).resolve_left hω.2
        obtain ⟨τ, hτ_mem, j, hτ_eq, hpush_eq⟩ := extract_push_mem hω.1.1 hmax
        exact ⟨(τ, j), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨hτ_mem, hτ_eq ▸ hextract hω.1.1 hmax hω.1.2⟩, Finset.mem_univ j⟩, hpush_eq⟩
    rw [hbij, Finset.sum_product_right, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hinj := (mem_typeARGWordsFirst.mp (Finset.mem_filter.mp hτ).1).1.2.1
    simp_rw [invA_rgInsertPush, add_comm (invA τ), pow_add, ← Finset.sum_mul,
      sum_q_pow_rankLT q hinj]
private lemma typeARGWordsFirst_zero (k : ℕ) :
    typeARGWordsFirst 0 k = if k = 0 then {Fin.elim0} else ∅ := by
  split_ifs with hk
  · subst hk; exact Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_typeARGWordsFirst.mpr
      ⟨⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun h ↦ absurd h (lt_irrefl 0),
        fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩,
        by rw [typeARGWordFirstMax_def]; simp⟩, fun _ _ ↦ funext fun t ↦ Fin.elim0 t⟩
  · exact Finset.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
      have hmax := (mem_typeARGWordsFirst.mp hω).2
      rw [typeARGWordFirstMax_def] at hmax; simp at hmax; exact hk hmax.symm
private lemma typeARGWordsFirst_succ_zero (n : ℕ) : typeARGWordsFirst (n + 1) 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
    obtain ⟨⟨-, -, h0eq, -⟩, hmax⟩ := mem_typeARGWordsFirst.mp hω
    have hle := Finset.le_sup (f := fun t : Fin (n + 1) ↦ (ω t).1)
      (Finset.mem_univ ⟨0, Nat.zero_lt_succ n⟩)
    rw [← typeARGWordFirstMax_def, hmax, h0eq (Nat.zero_lt_succ n)] at hle; omega

/-- Boundary formula $s_q^A(0, k) = \delta_{0k}$ for `qStirlingFirstA`. -/
theorem qStirlingFirstA_zero {A : Type*} [Semiring A] (q : A) (k : ℕ) :
    qStirlingFirstA q 0 k = if k = 0 then 1 else 0 := by
  rw [qStirlingFirstA_def, typeARGWordsFirst_zero]; split_ifs with hk
  · subst hk; rw [Finset.sum_singleton,
      show invA (Fin.elim0 : Fin 0 → ℕ × ℕ) = 0 by simp [invA_def], pow_zero]
  · simp

/-- Boundary vanishing $s_q^A(n + 1, 0) = 0$ for `qStirlingFirstA`. -/
theorem qStirlingFirstA_succ_zero {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    qStirlingFirstA q (n + 1) 0 = 0 := by
  rw [qStirlingFirstA_def, typeARGWordsFirst_succ_zero, Finset.sum_empty]

/-- Triangular recurrence $s_q^A(n + 1, k + 1) = s_q^A(n, k) + [n]_q \cdot s_q^A(n, k + 1)$ for
`qStirlingFirstA`. -/
theorem qStirlingFirstA_succ_succ {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    qStirlingFirstA q (n + 1) (k + 1) =
      qStirlingFirstA q n k + QAnalogue.qInt q n * qStirlingFirstA q n (k + 1) := by
  simpa [qStirlingFirstA_def] using sum_pow_invA_filter_succ_succ q (fun {_} _ ↦ True)
    (n := n) (k := k) (fun _ _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)

/-- Combinatorial realization: the generating function of
$\mathrm{inv}_A$ over $R_{(i)}^A(n, k)$ equals `qStirlingFirstARec q n k`. -/
theorem qStirlingFirstA_eq_rec {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    qStirlingFirstA q n k = qStirlingFirstARec q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [qStirlingFirstA_zero]
  | succ n ih => cases k with
    | zero => simp [qStirlingFirstA_succ_zero]
    | succ k => rw [qStirlingFirstA_succ_succ, qStirlingFirstARec_succ_succ, ih k, ih (k + 1)]

/-- Vanishing of `qStirlingFirstA` above the diagonal ($n < k$). -/
theorem qStirlingFirstA_eq_zero_of_lt {A : Type*} [Semiring A] (q : A) {n k : ℕ} (h : n < k) :
    qStirlingFirstA q n k = 0 := by
  rw [qStirlingFirstA_eq_rec, qStirlingFirstARec_eq_zero_of_lt q h]

/-- Specialization of `qStirlingFirstA` at $q = 1$: $s_1^A(n, k) = s(n, k)$. -/
theorem qStirlingFirstA_one {A : Type*} [Semiring A] (n k : ℕ) :
    qStirlingFirstA (1 : A) n k = (Nat.stirlingFirst n k : A) := by
  rw [qStirlingFirstA_def]
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, card_typeARGWordsFirst]

/-! ### Type A $r$-restricted growth words and $q,r$-Stirling numbers -/

/-- An $r$-restricted growth word of type $A$ of the first kind is a type $A$ RG-word of the
first kind of length $n \ge r$ whose first $r$ entries are $(1, 1), (2, 1), \dots, (r, 1)$. -/
def IsTypeARRGWordFirst {n : ℕ} (r : ℕ) (ω : Fin n → ℕ × ℕ) : Prop :=
  IsTypeARGWordFirst ω ∧
    ∃ hr : r ≤ n, ∀ t : Fin r, ω ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ = (t.1 + 1, 1)

/-- Unfolding characterization of `IsTypeARRGWordFirst`. -/
@[simp] theorem isTypeARRGWordFirst_iff {n r : ℕ} {ω : Fin n → ℕ × ℕ} :
    IsTypeARRGWordFirst r ω ↔ IsTypeARGWordFirst ω ∧
      ∃ hr : r ≤ n, ∀ t : Fin r, ω ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ = (t.1 + 1, 1) := by rfl

/-- Computable decidability of `IsTypeARRGWordFirst`. -/
instance instDecidablePredIsTypeARRGWordFirst {n r : ℕ} :
    DecidablePred (@IsTypeARRGWordFirst n r) :=
  fun ω ↦ decidable_of_iff (IsTypeARGWordFirst ω ∧ if hr : r ≤ n then
      ∀ t : Fin r, ω ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ = (t.1 + 1, 1) else False) (by
    rw [isTypeARRGWordFirst_iff]; refine and_congr Iff.rfl ?_; by_cases hr : r ≤ n <;> simp [hr])

/-- The finite set $R_{(i)}^A(n, k, r)$ of $r$-RG-words of type $A$ of the first kind of length
$n$ with maximum first coordinate $k$. -/
def typeARRGWordsFirst (n k r : ℕ) : Finset (Fin n → ℕ × ℕ) :=
  (typeARGWordsFirst n k).filter (IsTypeARRGWordFirst r)

/-- Definitional unfolding of `typeARRGWordsFirst`. -/
theorem typeARRGWordsFirst_def (n k r : ℕ) :
    typeARRGWordsFirst n k r = (typeARGWordsFirst n k).filter (IsTypeARRGWordFirst r) := by rfl

/-- Membership in `typeARRGWordsFirst n k r`. -/
@[simp] theorem mem_typeARRGWordsFirst {n k r : ℕ} {ω : Fin n → ℕ × ℕ} :
    ω ∈ typeARRGWordsFirst n k r ↔ IsTypeARRGWordFirst r ω ∧ typeARGWordFirstMax ω = k := by
  simp only [typeARRGWordsFirst, Finset.mem_filter, mem_typeARGWordsFirst, isTypeARRGWordFirst_iff]
  tauto

/-- Cycle-disjointness characterization under $\Phi^A$: $\Phi^A(\pi)$ is an $r$-RG-word iff
$r \le n$ and no two elements of $\{1, \dots, r\}$ lie in the same cycle of $\pi$. -/
theorem isTypeARRGWordFirst_phiA_iff {n : ℕ} (r : ℕ) (π : Equiv.Perm (Fin n)) :
    IsTypeARRGWordFirst r (phiA π) ↔ ∃ hr : r ≤ n, ∀ s t : Fin r,
      π.SameCycle ⟨s.1, Nat.lt_of_lt_of_le s.2 hr⟩ ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ → s = t := by
  have hRG : IsTypeARGWordFirst (phiA π) :=
    (mem_typeARGWordsFirst.mp (phiAEquiv n (TauCeti.orbitCount π) ⟨π, rfl⟩).2).1
  rw [isTypeARRGWordFirst_iff]; simp only [hRG, true_and]; constructor
  · rintro ⟨hr, hpref⟩; refine ⟨hr, fun s t hsc ↦ ?_⟩
    have hfst := (phiA_fst_eq_iff_sameCycle π _ _).mpr hsc
    rw [hpref s, hpref t] at hfst; exact Fin.ext (by dsimp only at hfst; omega)
  · rintro ⟨hr, hdisj⟩
    exact ⟨hr, fun t ↦ phiA_apply_prefix_of_pairwise_not_sameCycle π hr hdisj t⟩

private def rStirlingFirstAux (r : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (n + r) * rStirlingFirstAux r n 0
  | n + 1, k + 1 => rStirlingFirstAux r n k + (n + r) * rStirlingFirstAux r n (k + 1)

private theorem rStirlingFirstAux_zero_succ_zero : ∀ m : ℕ, rStirlingFirstAux 0 (m + 1) 0 = 0
  | 0 => by simp [rStirlingFirstAux]
  | m + 1 => by rw [rStirlingFirstAux, rStirlingFirstAux_zero_succ_zero m, mul_zero]

/-- Broder's $r$-Stirling number of the first kind $\genfrac{[}{]}{0pt}{}{n}{k}_r$, counting
permutations of $\{1, \dots, n\}$ with $k$ cycles in which $\{1, \dots, r\}$ lie in distinct
cycles. -/
def _root_.Nat.rStirlingFirst (r n k : ℕ) : ℕ :=
  if r ≤ n ∧ r ≤ k then rStirlingFirstAux r (n - r) (k - r) else 0

private theorem rStirlingFirst_eq_zero_of_lt_left {r n k : ℕ} (h : n < r) :
    Nat.rStirlingFirst r n k = 0 := by
  simp [Nat.rStirlingFirst, Nat.not_le.mpr h]

private theorem rStirlingFirst_eq_zero_of_lt_right {r n k : ℕ} (h : k < r) :
    Nat.rStirlingFirst r n k = 0 := by
  simp [Nat.rStirlingFirst, Nat.not_le.mpr h]

private theorem rStirlingFirst_succ_succ_of_le {r n k : ℕ} (hr : r ≤ n) :
    Nat.rStirlingFirst r (n + 1) (k + 1) =
      Nat.rStirlingFirst r n k + n * Nat.rStirlingFirst r n (k + 1) := by
  rcases lt_trichotomy (k + 1) r with hlt | heq | hgt
  · have hk : k < r := by omega
    rw [rStirlingFirst_eq_zero_of_lt_right hlt, rStirlingFirst_eq_zero_of_lt_right hk,
      rStirlingFirst_eq_zero_of_lt_right hlt, mul_zero, add_zero]
  · have hk : k < r := by omega
    have hnr : n + 1 - r = n - r + 1 := by omega
    have hadd : n - r + r = n := by omega
    rw [rStirlingFirst_eq_zero_of_lt_right hk, zero_add]
    simp only [Nat.rStirlingFirst, hr, show r ≤ n + 1 by omega, heq, le_rfl, and_self,
      ↓reduceIte, hnr, Nat.sub_self, rStirlingFirstAux, hadd]
  · have hkr : r ≤ k := by omega
    have hkr' : r ≤ k + 1 := by omega
    have hnr : n + 1 - r = n - r + 1 := by omega
    have hksub : k + 1 - r = k - r + 1 := by omega
    have hadd : n - r + r = n := by omega
    simp only [Nat.rStirlingFirst, hr, show r ≤ n + 1 by omega, hkr, hkr', and_self,
      ↓reduceIte, hnr, hksub, rStirlingFirstAux, hadd]

/-- The type $A$ $q,r$-Stirling number of the first kind:
$s_q^A(n, k, r) = \sum_{\omega \in R_{(i)}^A(n, k, r)} q^{\mathrm{inv}_A(\omega)}$. -/
def qrStirlingFirstA {A : Type*} [Semiring A] (q : A) (n k r : ℕ) : A :=
  ∑ ω ∈ typeARRGWordsFirst n k r, q ^ invA ω

/-- Definitional unfolding of `qrStirlingFirstA`. -/
theorem qrStirlingFirstA_def {A : Type*} [Semiring A] (q : A) (n k r : ℕ) :
    qrStirlingFirstA q n k r = ∑ ω ∈ typeARRGWordsFirst n k r, q ^ invA ω := by rfl

/-- Reduction at $r = 0$: $s_q^A(n, k, 0) = s_q^A(n, k)$. -/
theorem qrStirlingFirstA_zero_right {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    qrStirlingFirstA q n k 0 = qStirlingFirstA q n k := by
  have hset : typeARRGWordsFirst n k 0 = typeARGWordsFirst n k := by
    ext ω; simp only [mem_typeARRGWordsFirst, isTypeARRGWordFirst_iff, mem_typeARGWordsFirst]
    exact ⟨fun ⟨⟨h, _⟩, hm⟩ ↦ ⟨h, hm⟩,
      fun ⟨h, hm⟩ ↦ ⟨⟨h, Nat.zero_le n, fun t ↦ Fin.elim0 t⟩, hm⟩⟩
  rw [qrStirlingFirstA_def, qStirlingFirstA_def, hset]

/-- Vanishing when $k < r$: $s_q^A(n, k, r) = 0$. -/
theorem qrStirlingFirstA_eq_zero_of_lt {A : Type*} [Semiring A] (q : A)
    {n k r : ℕ} (h : k < r) : qrStirlingFirstA q n k r = 0 := by
  have hempty : typeARRGWordsFirst n k r = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
      obtain ⟨⟨-, hr, hpref⟩, hmax⟩ := mem_typeARRGWordsFirst.mp hω
      let t : Fin r := ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt h) Nat.one_pos⟩
      have hle := Finset.le_sup (f := fun u : Fin n ↦ (ω u).1)
        (Finset.mem_univ ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩)
      rw [← typeARGWordFirstMax_def, hmax, hpref t] at hle; dsimp [t] at hle; omega
  rw [qrStirlingFirstA_def, hempty, Finset.sum_empty]

/-- Vanishing when $n < r$: $s_q^A(n, k, r) = 0$. -/
theorem qrStirlingFirstA_eq_zero_of_lt_left {A : Type*} [Semiring A] (q : A)
    {n k r : ℕ} (h : n < r) : qrStirlingFirstA q n k r = 0 := by
  have hempty : typeARRGWordsFirst n k r = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
      obtain ⟨⟨-, hr, -⟩, -⟩ := mem_typeARRGWordsFirst.mp hω; omega
  rw [qrStirlingFirstA_def, hempty, Finset.sum_empty]

/-- Boundary evaluation at $n = 0, r = 0$: $s_q^A(0, k, 0) = \delta_{0k}$. -/
theorem qrStirlingFirstA_zero_left {A : Type*} [Semiring A] (q : A) (k : ℕ) :
    qrStirlingFirstA q 0 k 0 = if k = 0 then 1 else 0 := by
  rw [qrStirlingFirstA_zero_right, qStirlingFirstA_zero]

/-- Boundary evaluation at $n = k = 0$ and $r \ne 0$: $s_q^A(0, 0, r) = 0$, witnessing the
boundary erratum in `\label{recursion q,r version type A}` of `arXiv:2401.08365`. -/
theorem qrStirlingFirstA_zero_left_ne {A : Type*} [Semiring A] (q : A) {r : ℕ} (hr : r ≠ 0) :
    qrStirlingFirstA q 0 0 r = 0 := qrStirlingFirstA_eq_zero_of_lt_left q (Nat.pos_of_ne_zero hr)

/-- Diagonal boundary evaluation $s_q^A(r, r, r) = 1$. -/
theorem qrStirlingFirstA_self_self_self {A : Type*} [Semiring A] (q : A) (r : ℕ) :
    qrStirlingFirstA q r r r = 1 := by
  let ω₀ : Fin r → ℕ × ℕ := fun t ↦ (t.1 + 1, 1)
  have hω₀_app : ∀ t : Fin r, ω₀ t = (t.1 + 1, 1) := fun _ ↦ rfl
  have hω₀_rg : IsTypeARGWordFirst ω₀ := by
    refine ⟨fun t ↦ by have := t.isLt; simp only [hω₀_app]; omega,
      fun s t h ↦ Fin.ext (by have := congrArg Prod.fst h; simp only [hω₀_app] at this; omega),
      fun _ ↦ Prod.ext rfl rfl, fun t ht ↦ ?_, fun _ _ _ ↦ rfl, fun t _ hsup ↦ ?_⟩
    · have hmem : (⟨t.1 - 1, by omega⟩ : Fin r) ∈ Finset.univ.filter (· < t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩
      have hsup' := Finset.le_sup (f := fun s : Fin r ↦ (ω₀ s).1) hmem
      change (ω₀ ⟨t.1 - 1, _⟩).1 ≤ _ at hsup'; rw [hω₀_app] at hsup' ⊢; dsimp only at hsup'; omega
    · have hle : (Finset.univ.filter (· < t)).sup (fun s ↦ (ω₀ s).1) ≤ t.1 := Finset.sup_le
        fun s hs ↦ by have hlt : s.1 < t.1 := (Finset.mem_filter.mp hs).2; rw [hω₀_app]; omega
      rw [hω₀_app] at hsup; omega
  have hω₀_max : typeARGWordFirstMax ω₀ = r := by
    rw [typeARGWordFirstMax_def]; rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp
    · refine le_antisymm (Finset.sup_le fun t _ ↦ by have := t.isLt; rw [hω₀_app]; omega) ?_
      have hsup' := Finset.le_sup (f := fun t : Fin r ↦ (ω₀ t).1)
        (Finset.mem_univ (⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩ : Fin r))
      change (ω₀ ⟨r - 1, _⟩).1 ≤ _ at hsup'; rw [hω₀_app] at hsup'; dsimp only at hsup'; omega
  have hset : typeARRGWordsFirst r r r = {ω₀} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨mem_typeARRGWordsFirst.mpr ⟨⟨hω₀_rg, le_rfl, fun _ ↦ rfl⟩, hω₀_max⟩, fun ω hω ↦ by
      rw [mem_typeARRGWordsFirst, isTypeARRGWordFirst_iff] at hω; funext t
      exact hω.1.2.choose_spec t⟩
  have hinv : invA ω₀ = 0 := by
    rw [invA_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨i, j⟩ _ ⟨hij, hlex⟩; rw [pairLexLT_iff] at hlex
    have : i.1 < j.1 := hij; simp only [hω₀_app] at hlex; omega
  rw [qrStirlingFirstA_def, hset, Finset.sum_singleton, hinv, pow_zero]
private lemma isTypeARRGWordFirst_snoc {n r : ℕ} {f : Fin n → ℕ × ℕ} {a : ℕ × ℕ} (hr : r ≤ n)
    (hRG : IsTypeARGWordFirst (snocPair f a))
    (hpref : ∀ t : Fin r, f ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ = (t.1 + 1, 1)) :
    IsTypeARRGWordFirst r (snocPair f a) := by
  rw [isTypeARRGWordFirst_iff]; refine ⟨hRG, Nat.le_succ_of_le hr, fun t ↦ ?_⟩
  rw [show (⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.le_succ_of_le hr)⟩ : Fin (n + 1)) =
    (⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ : Fin n).castSucc from Fin.ext rfl, snocPair_castSucc]
  exact hpref t

/-- Triangular recurrence for $q,r$-Stirling numbers:
for $r \le n$, $s_q^A(n + 1, k + 1, r) = s_q^A(n, k, r) + [n]_q \cdot s_q^A(n, k + 1, r)$. -/
theorem qrStirlingFirstA_succ_succ_of_le {A : Type*} [Semiring A] (q : A) {n k r : ℕ}
    (hr : r ≤ n) :
    qrStirlingFirstA q (n + 1) (k + 1) r =
      qrStirlingFirstA q n k r + QAnalogue.qInt q n * qrStirlingFirstA q n (k + 1) r := by
  have h := sum_pow_invA_filter_succ_succ q (fun {_} ω ↦ IsTypeARRGWordFirst r ω) (n := n)
    (k := k)
    (fun {ω} hω hmax hrrg ↦ by
      rw [isTypeARRGWordFirst_iff] at hrrg ⊢
      exact ⟨(mem_typeARGWordsFirst.mp (init_mem_of_max_eq hω hmax).1).1, hr,
        fun t ↦ hrrg.2.choose_spec t⟩)
    (fun {τ} hτ hrrg ↦ by
      rw [isTypeARRGWordFirst_iff] at hrrg
      exact isTypeARRGWordFirst_snoc hr (mem_typeARGWordsFirst.mp (rgInsertLast_mem hτ).1).1
        hrrg.2.choose_spec)
    (fun {ω} hω hmax hrrg ↦ by
      have hex := extract_push_mem hω hmax
      have hlast2 : 1 ≤ (ω (Fin.last n)).2 :=
        ((mem_typeARGWordsFirst.mp hω).1.1 (Fin.last n)).2.2.1
      rw [isTypeARRGWordFirst_iff] at hrrg ⊢
      refine ⟨hex.choose_spec.2.choose_spec.1 ▸ (mem_typeARGWordsFirst.mp hex.choose_spec.1).1,
        hr, fun t ↦ ?_⟩
      dsimp only [shiftDownPair]
      rw [show ω (⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ : Fin n).castSucc = (t.1 + 1, 1) from
          hrrg.2.choose_spec t,
        ite_eq_right_iff.mpr fun h ↦ by have := h.2; dsimp only at this; omega])
    (fun {τ} j hτ hrrg ↦ by
      have hj2 : 1 ≤ (τ j).2 := ((mem_typeARGWordsFirst.mp hτ).1.1 j).2.2.1
      rw [isTypeARRGWordFirst_iff] at hrrg
      refine isTypeARRGWordFirst_snoc hr
        (mem_typeARGWordsFirst.mp (rgInsertPush_mem hτ j).1).1 fun t ↦ ?_
      dsimp only [shiftUpPair]
      rw [hrrg.2.choose_spec t,
        ite_eq_right_iff.mpr fun h ↦ by have := h.2; dsimp only at this; omega])
  simpa [qrStirlingFirstA_def, typeARRGWordsFirst_def] using h

/-- Enumeration of $r$-RG-words of type $A$ of the first kind: for $r \le n$,
$\#R_{(i)}^A(n, k, r) = \genfrac{[}{]}{0pt}{}{n}{k}_r$. -/
theorem card_typeARRGWordsFirst {n k r : ℕ} (hr : r ≤ n) :
    #(typeARRGWordsFirst n k r) = Nat.rStirlingFirst r n k := by
  have hcard : ∀ n k, qrStirlingFirstA (1 : ℕ) n k r = #(typeARRGWordsFirst n k r) := fun n k ↦ by
    simp [qrStirlingFirstA_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction m generalizing k with
  | zero =>
    rw [Nat.add_zero]
    rcases lt_trichotomy k r with hlt | rfl | hgt
    · rw [← hcard, qrStirlingFirstA_eq_zero_of_lt 1 hlt, rStirlingFirst_eq_zero_of_lt_right hlt]
    · rw [← hcard, qrStirlingFirstA_self_self_self]
      simp [Nat.rStirlingFirst, rStirlingFirstAux]
    · have hempty : typeARRGWordsFirst r k r = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
          obtain ⟨hrrg, hmax⟩ := mem_typeARRGWordsFirst.mp hω
          rw [isTypeARRGWordFirst_iff] at hrrg
          have hle : typeARGWordFirstMax ω ≤ r := by
            rw [typeARGWordFirstMax_def]
            exact Finset.sup_le fun t _ ↦ by
              have hlt' := t.isLt
              rw [hrrg.2.choose_spec t]
              omega
          omega
      rw [hempty, Finset.card_empty]
      have hkr : k - r = (k - r - 1) + 1 := by omega
      rw [Nat.rStirlingFirst, ite_eq_left ⟨le_rfl, hgt.le⟩, Nat.sub_self, hkr, rStirlingFirstAux]
  | succ m ih =>
    cases k with
    | zero =>
      cases r with
      | zero =>
        rw [Nat.zero_add, ← hcard, qrStirlingFirstA_zero_right, qStirlingFirstA_one,
          Nat.stirlingFirst_succ_zero]
        simp [Nat.rStirlingFirst, rStirlingFirstAux_zero_succ_zero]
      | succ r =>
        rw [← hcard, qrStirlingFirstA_eq_zero_of_lt 1 (Nat.succ_pos r),
          rStirlingFirst_eq_zero_of_lt_right (Nat.succ_pos r)]
    | succ k =>
      have hrec := qrStirlingFirstA_succ_succ_of_le (1 : ℕ) (n := r + m) (k := k)
        (Nat.le_add_right r m)
      simp only [hcard, QAnalogue.qInt_one_left, Nat.cast_id] at hrec
      rw [← Nat.add_assoc, hrec, ih (k := k), ih (k := k + 1),
        rStirlingFirst_succ_succ_of_le (Nat.le_add_right r m)]

/-- Specialization of `qrStirlingFirstA` at $q = 1$:
$s_1^A(n, k, r) = \genfrac{[}{]}{0pt}{}{n}{k}_r$. -/
theorem qrStirlingFirstA_one {A : Type*} [Semiring A] (n k r : ℕ) :
    qrStirlingFirstA (1 : A) n k r = (Nat.rStirlingFirst r n k : A) := by
  by_cases hr : r ≤ n
  · rw [qrStirlingFirstA_def]
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, card_typeARRGWordsFirst hr]
  · have hlt : n < r := Nat.lt_of_not_ge hr
    rw [qrStirlingFirstA_eq_zero_of_lt_left 1 hlt, rStirlingFirst_eq_zero_of_lt_left hlt,
      Nat.cast_zero]

end Papers.arxiv_2401_08365
