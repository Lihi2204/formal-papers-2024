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

public import Papers.arxiv_2401_08365.TypeBFirstStats
public import Papers.arxiv_2401_08365.TypeAFirstQStirling
public import PaperLib.Combinatorics.TypeBStirling.Basic
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import all Papers.arxiv_2401_08365.TypeBFirstRGWords
import Mathlib.Tactic.Abel

/-!
# Type B $q$- and $q,r$-Stirling Numbers of the First Kind

Formalizes $s_q^B(n, k)$, $s_q^B(n, k, r)$, $s^B(n, k, r)$, their triangular recurrences and
boundary evaluations (including the $s_q^B(n, 0)$ expansion in terms of $s_{q^2}^A(n, \ell)$), the
$q = 1$ bridge to `typeBStirlingFirst` and `Nat.stirlingFirstB`, the rising-factorial introduction
equation, Example 4.13 on twelve insertions, and the transition-polynomial generating functions and
corollaries from Eli Bagno and David Garber, *Combinatorics of $q,r$-analogues of Stirling numbers
of type $B$* (`arXiv:2401.08365v1`), proved under standard Lean axioms.

## Source correspondence

- `main.tex`, lines 142–145,
  lines 294–303 (Proposition `\label{recursion theorem first kind}`), and lines 778–1063
  (Sections 4.2.2–4.2.4: Definitions, Propositions `\label{recursion q version}`, Corollary, and
  worked examples).

## Formalization Notes

- In `main.tex`, lines 929–930
  (Proposition `\label{recursion q,r version}` in `arXiv:2401.08365v1`), the boundary conditions
  state both $s_q^B(n, k, r) = 0$ for $0 \le k < r$ and $s_q^B(0, k, r) = \delta_{0k}$. When
  $n = k = 0$ and $r \ge 1$, these conflict: by Definition `\ref{def_RGB_kind1_ver_r}`
  (`IsTypeBRRGWordFirst`), no length-$0$ word begins with $(-1, 1)\cdots(-r, 1)$, so
  $s_q^B(0, 0, r) = 0$ (`qrStirlingFirstB_zero_left_ne`), whereas $s_q^B(0, k, 0) = \delta_{0k}$
  (`qrStirlingFirstB_zero_left`).
-/

public section

namespace Papers.arxiv_2401_08365

open scoped Finset Polynomial

/-! ### Definitions, cycle-count enumeration, and boundary values -/

/-- The $q$-Stirling number of type $B$ of the first kind
$s_q^B(n, k) = \sum_{\omega \in R^B_{(i)}(n, k)} q^{\mathrm{finv}(\omega)}$. -/
def qStirlingFirstB {A : Type*} [Semiring A] (q : A) (n k : ℕ) : A :=
  ∑ ω ∈ typeBRGWordsFirst n k, q ^ finv ω

/-- Definitional unfolding of `qStirlingFirstB`. -/
theorem qStirlingFirstB_def {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    qStirlingFirstB q n k = ∑ ω ∈ typeBRGWordsFirst n k, q ^ finv ω := by rfl

/-- The $q,r$-Stirling number of type $B$ of the first kind
$s_q^B(n, k, r) = \sum_{\omega \in R^B_{(i)}(n, k, r)} q^{\mathrm{finv}(\omega)}$. -/
def qrStirlingFirstB {A : Type*} [Semiring A] (q : A) (n k r : ℕ) : A :=
  ∑ ω ∈ typeBRRGWordsFirst n k r, q ^ finv ω

/-- Definitional unfolding of `qrStirlingFirstB`. -/
theorem qrStirlingFirstB_def {A : Type*} [Semiring A] (q : A) (n k r : ℕ) :
    qrStirlingFirstB q n k r = ∑ ω ∈ typeBRRGWordsFirst n k r, q ^ finv ω := by rfl

/-- The $r$-Stirling number of type $B$ of the first kind $s^B(n, k, r)$: signed permutations in
$B_n$ with $k$ non-split cycles such that $1, \dots, r$ lie in distinct non-split cycles
($r \le n$). -/
def typeBRStirlingFirst (n k r : ℕ) : ℕ :=
  #{π : SignedPerm n | nonSplitCycleCount π = k ∧ ∃ hr : r ≤ n,
    (∀ t : Fin r, IsNonSplitBaseAt π ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩) ∧
    (∀ s t : Fin r,
      π.perm.SameCycle ⟨s.1, Nat.lt_of_lt_of_le s.2 hr⟩ ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ →
        s = t)}

/-- Definitional unfolding of `typeBRStirlingFirst`. -/
theorem typeBRStirlingFirst_def (n k r : ℕ) :
    typeBRStirlingFirst n k r =
      #{π : SignedPerm n | nonSplitCycleCount π = k ∧ ∃ hr : r ≤ n,
        (∀ t : Fin r, IsNonSplitBaseAt π ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩) ∧
        (∀ s t : Fin r,
          π.perm.SameCycle ⟨s.1, Nat.lt_of_lt_of_le s.2 hr⟩ ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ →
            s = t)} := by rfl

/-- Bijective enumeration $|R^B_{(i)}(n, k, r)| = s^B(n, k, r)$ via $\Phi^B$. -/
theorem card_typeBRRGWordsFirst (n k r : ℕ) :
    #(typeBRRGWordsFirst n k r) = typeBRStirlingFirst n k r := by
  rw [typeBRStirlingFirst_def, ← Fintype.card_coe, ← Fintype.card_coe (Finset.univ.filter _)]
  symm; refine Fintype.card_congr
    { toFun := fun ⟨π, hπ⟩ ↦ let h := (Finset.mem_filter.mp hπ).2
        ⟨(phiBEquiv n k ⟨π, h.1⟩).1, mem_typeBRRGWordsFirst.mpr
          ⟨(isTypeBRRGWordFirst_phiB_iff r π).mpr h.2,
            (mem_typeBRGWordsFirst.mp (phiBEquiv n k ⟨π, h.1⟩).2).2⟩⟩
      invFun := fun ⟨ω, hω⟩ ↦
        let h := mem_typeBRRGWordsFirst.mp hω
        let hm := mem_typeBRGWordsFirst.mpr ⟨(isTypeBRRGWordFirst_iff.mp h.1).1, h.2⟩
        let π := (phiBEquiv n k).symm ⟨ω, hm⟩
        ⟨π.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.2, by
          rw [← isTypeBRRGWordFirst_phiB_iff, show phiB π.1 = (phiBEquiv n k π).1 from rfl,
            (phiBEquiv n k).apply_symm_apply ⟨ω, hm⟩]; exact h.1⟩⟩
      left_inv := fun ⟨π, hπ⟩ ↦ Subtype.ext <| by
        dsimp only; exact congrArg Subtype.val
          ((phiBEquiv n k).symm_apply_apply ⟨π, (Finset.mem_filter.mp hπ).2.1⟩)
      right_inv := fun ⟨ω, hω⟩ ↦ Subtype.ext <| by
        dsimp only; let h := mem_typeBRRGWordsFirst.mp hω
        exact congrArg Subtype.val ((phiBEquiv n k).apply_symm_apply
          ⟨ω, mem_typeBRGWordsFirst.mpr ⟨(isTypeBRRGWordFirst_iff.mp h.1).1, h.2⟩⟩) }

/-- Specialization at $q = 1$: $s_1^B(n, k) = s^B(n, k)$ over any semiring `A`. -/
theorem qStirlingFirstB_one {A : Type*} [Semiring A] (n k : ℕ) :
    qStirlingFirstB (1 : A) n k = (typeBStirlingFirst n k : A) := by
  rw [qStirlingFirstB_def, ← card_typeBRGWordsFirst n k]; simp

/-- Specialization at $q = 1$: $s_1^B(n, k, r) = s^B(n, k, r)$ over any semiring `A`. -/
theorem qrStirlingFirstB_one {A : Type*} [Semiring A] (n k r : ℕ) :
    qrStirlingFirstB (1 : A) n k r = (typeBRStirlingFirst n k r : A) := by
  rw [qrStirlingFirstB_def, ← card_typeBRRGWordsFirst n k r]; simp

/-- Reduction at $r = 0$: $s_q^B(n, k, 0) = s_q^B(n, k)$. -/
theorem qrStirlingFirstB_zero_right {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    qrStirlingFirstB q n k 0 = qStirlingFirstB q n k := by
  rw [qrStirlingFirstB_def, qStirlingFirstB_def, show typeBRRGWordsFirst n k 0 =
    typeBRGWordsFirst n k from by
      ext ω; simp only [mem_typeBRRGWordsFirst, isTypeBRRGWordFirst_iff, mem_typeBRGWordsFirst]
      exact ⟨fun ⟨⟨h, _⟩, hn⟩ ↦ ⟨h, hn⟩,
        fun ⟨h, hn⟩ ↦ ⟨⟨h, Nat.zero_le n, fun t ↦ Fin.elim0 t⟩, hn⟩⟩]

private lemma ite_then {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private lemma ite_else {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private lemma isTypeBRGWordFirst_empty (ω : Fin 0 → ℤ × ℤ) : IsTypeBRGWordFirst ω :=
  isTypeBRGWordFirst_iff.mpr ⟨fun t ↦ Fin.elim0 t, fun s t _ ↦ Subsingleton.elim s t,
    fun h ↦ absurd h (by omega), fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩
private lemma negLabels_empty (ω : Fin 0 → ℤ × ℤ) : typeBRGWordFirstNegLabels ω = 0 := by
  rw [(isTypeBRGWordFirst_empty ω).typeBRGWordFirstNegLabels_eq_card_filter,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun t _ ↦ Fin.elim0 t

/-- Boundary evaluation $s_q^B(0, k) = \delta_{0k}$ over any semiring `A`. -/
theorem qStirlingFirstB_zero {A : Type*} [Semiring A] (q : A) (k : ℕ) :
    qStirlingFirstB q 0 k = if k = 0 then 1 else 0 := by
  rw [qStirlingFirstB_def]; by_cases hk : k = 0
  · subst hk; rw [show typeBRGWordsFirst 0 0 = {Fin.elim0} from
      Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_typeBRGWordsFirst.mpr
        ⟨isTypeBRGWordFirst_empty _, negLabels_empty _⟩, fun _ _ ↦ funext fun t ↦ Fin.elim0 t⟩,
      Finset.sum_singleton, show finv (Fin.elim0 : Fin 0 → ℤ × ℤ) = 0 from by
        rw [finv_def, invB_def, negStat_def]; decide, pow_zero, ite_then rfl]
  · rw [show typeBRGWordsFirst 0 k = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
        hk ((mem_typeBRGWordsFirst.mp hω).2.symm.trans (negLabels_empty ω)),
      Finset.sum_empty, ite_else hk]

/-- Boundary evaluation at $n = 0, r = 0$: $s_q^B(0, k, 0) = \delta_{0k}$. -/
theorem qrStirlingFirstB_zero_left {A : Type*} [Semiring A] (q : A) (k : ℕ) :
    qrStirlingFirstB q 0 k 0 = if k = 0 then 1 else 0 := by
  rw [qrStirlingFirstB_zero_right, qStirlingFirstB_zero]

private lemma typeBRGWordsFirst_eq_empty_of_lt {n k : ℕ} (h : n < k) :
    typeBRGWordsFirst n k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
  rcases mem_typeBRGWordsFirst.mp hω with ⟨hv, hn⟩
  rw [hv.typeBRGWordFirstNegLabels_eq_card_filter] at hn
  have hle : #{t : Fin n | (ω t).1 < 0 ∧ (ω t).2 = 1} ≤ n := by
    simpa using (Finset.univ.filter (fun t : Fin n ↦ (ω t).1 < 0 ∧ (ω t).2 = 1)).card_le_univ
  omega

/-- Vanishing above the diagonal: $s_q^B(n, k) = 0$ whenever $n < k$. -/
theorem qStirlingFirstB_eq_zero_of_lt {A : Type*} [Semiring A] (q : A) {n k : ℕ}
    (h : n < k) : qStirlingFirstB q n k = 0 := by
  rw [qStirlingFirstB_def, typeBRGWordsFirst_eq_empty_of_lt h, Finset.sum_empty]

/-- Vanishing when $k < r$: $s_q^B(n, k, r) = 0$. -/
theorem qrStirlingFirstB_eq_zero_of_lt {A : Type*} [Semiring A] (q : A) {n k r : ℕ}
    (h : k < r) : qrStirlingFirstB q n k r = 0 := by
  rw [qrStirlingFirstB_def, show typeBRRGWordsFirst n k r = ∅ from
    Finset.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
      rcases isTypeBRRGWordFirst_iff.mp (mem_typeBRRGWordsFirst.mp hω).1 with ⟨hv, hrn, hp⟩
      have hneg := (mem_typeBRRGWordsFirst.mp hω).2
      rw [hv.typeBRGWordFirstNegLabels_eq_card_filter] at hneg
      have hle := Finset.card_le_card (s := Finset.univ.image (Fin.castLE hrn))
        (t := Finset.univ.filter (fun s : Fin n ↦ (ω s).1 < 0 ∧ (ω s).2 = 1)) fun _ hs ↦ by
          rcases Finset.mem_image.mp hs with ⟨t, _, rfl⟩
          have hpt : ω (Fin.castLE hrn t) = (-((t.1 : ℤ) + 1), 1) := hp t
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpt]; exact ⟨by omega, rfl⟩⟩
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrn), Finset.card_univ,
        Fintype.card_fin] at hle; omega, Finset.sum_empty]

/-- Vanishing when $n < r$: $s_q^B(n, k, r) = 0$. -/
theorem qrStirlingFirstB_eq_zero_of_lt_left {A : Type*} [Semiring A] (q : A) {n k r : ℕ}
    (h : n < r) : qrStirlingFirstB q n k r = 0 := by
  rw [qrStirlingFirstB_def, show typeBRRGWordsFirst n k r = ∅ from
    Finset.eq_empty_iff_forall_notMem.mpr fun _ hω ↦ by
      rcases isTypeBRRGWordFirst_iff.mp (mem_typeBRRGWordsFirst.mp hω).1 with ⟨-, hrn, -⟩; omega,
    Finset.sum_empty]

/-- Vanishing above the diagonal: $s_q^B(n, k, r) = 0$ whenever $n < k$. -/
theorem qrStirlingFirstB_eq_zero_of_gt {A : Type*} [Semiring A] (q : A) {n k r : ℕ}
    (h : n < k) : qrStirlingFirstB q n k r = 0 := by
  rw [qrStirlingFirstB_def, show typeBRRGWordsFirst n k r = ∅ from
    Finset.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
      Finset.notMem_empty ω (typeBRGWordsFirst_eq_empty_of_lt h ▸ mem_typeBRGWordsFirst.mpr
        ⟨(isTypeBRRGWordFirst_iff.mp (mem_typeBRRGWordsFirst.mp hω).1).1,
          (mem_typeBRRGWordsFirst.mp hω).2⟩), Finset.sum_empty]

/-- Erratum witness for `\label{recursion q,r version}`: when $n = k = 0$ and $r \ne 0$,
$s_q^B(0, 0, r) = 0 \ne 1$. -/
theorem qrStirlingFirstB_zero_left_ne {A : Type*} [Semiring A] (q : A) {r : ℕ} (hr : r ≠ 0) :
    qrStirlingFirstB q 0 0 r = 0 :=
  qrStirlingFirstB_eq_zero_of_lt_left q (Nat.pos_of_ne_zero hr)

/-- Diagonal boundary evaluation $s_q^B(r, r, r) = 1$. -/
theorem qrStirlingFirstB_self_self_self {A : Type*} [Semiring A] (q : A) (r : ℕ) :
    qrStirlingFirstB q r r r = 1 := by
  let ω₀ : Fin r → ℤ × ℤ := fun t ↦ (-((t.1 : ℤ) + 1), 1)
  have happ : ∀ t : Fin r, ω₀ t = (-((t.1 : ℤ) + 1), 1) := fun _ ↦ rfl
  have hrg : IsTypeBRGWordFirst ω₀ := isTypeBRGWordFirst_iff.mpr
    ⟨fun t ↦ by have := t.isLt; simp only [happ]; omega,
      fun _ _ h ↦ Fin.ext (by have := congrArg Prod.fst h; simp only [happ] at this; omega),
      fun hr ↦ Or.inr (happ ⟨0, hr⟩), fun t ht ↦ by
        have hs := Finset.le_sup (s := Finset.univ.filter (· < t))
          (f := fun s : Fin r ↦ (ω₀ s).1.natAbs) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ (⟨t.1 - 1, by omega⟩ : Fin r), Fin.mk_lt_mk.mpr (by omega)⟩)
        change (ω₀ ⟨t.1 - 1, _⟩).1.natAbs ≤ _ at hs; simp only [happ] at hs ⊢; omega,
      fun _ _ _ ↦ rfl, fun t _ hsup ↦ by
        have hle : (Finset.univ.filter (· < t)).sup (fun s ↦ (ω₀ s).1.natAbs) ≤ t.1 :=
          Finset.sup_le fun s hs ↦ by have := (Finset.mem_filter.mp hs).2; rw [happ]; omega
        rw [happ] at hsup; omega⟩
  have hneg : typeBRGWordFirstNegLabels ω₀ = r := by
    rw [hrg.typeBRGWordFirstNegLabels_eq_card_filter, Finset.filter_true_of_mem fun t _ ↦ by
        rw [happ]; exact ⟨by omega, rfl⟩, Finset.card_univ, Fintype.card_fin]
  have hset : typeBRRGWordsFirst r r r = {ω₀} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨mem_typeBRRGWordsFirst.mpr ⟨isTypeBRRGWordFirst_iff.mpr ⟨hrg, le_rfl, fun _ ↦ rfl⟩, hneg⟩,
      fun _ hω ↦ funext fun t ↦
        (isTypeBRRGWordFirst_iff.mp (mem_typeBRRGWordsFirst.mp hω).1).2.choose_spec t⟩
  have hfinv : finv ω₀ = 0 := by
    rw [finv_def, show invB ω₀ = 0 from by
        rw [invB_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨i, j⟩ _ ⟨hij, hlex⟩; rw [absLexLT_iff, absLexLE_iff] at hlex
        have : i.1 < j.1 := hij; simp only [happ] at hlex; omega,
      show negStat ω₀ = 0 from by
        rw [negStat_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ h; simp only [happ] at h; omega]
  rw [qrStirlingFirstB_def, hset, Finset.sum_singleton, hfinv, pow_zero]

/-! ### Private deletion/insertion machinery for $s_q^B(n, k, r)$ -/

private theorem fst_natAbs_le_idx_add_one {n : ℕ} {ω : Fin n → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) (t : Fin n) : (ω t).1.natAbs ≤ t.val + 1 := by
  have hraw := isTypeBRGWordFirst_iff.mp hω
  suffices ∀ m (s : Fin n), s.val = m → (ω s).1.natAbs ≤ m + 1 from this t.val t rfl
  intro m; induction m using Nat.strongRecOn with | ind m ih =>
  intro s hs; rcases Nat.eq_zero_or_pos s.val with hs0 | hspos
  · have h0 := Nat.zero_lt_of_lt s.isLt
    rcases hraw.2.2.1 h0 with h | h <;> (rw [show s = ⟨0, h0⟩ from Fin.ext hs0, h]; simp)
  · have hsup : (Finset.univ.filter (· < s)).sup (fun v ↦ (ω v).1.natAbs) ≤ m :=
      Finset.sup_le fun v hv ↦ by
        have hlt := hs ▸ Fin.lt_def.mp (Finset.mem_filter.mp hv).2
        have := ih v.val hlt v rfl; omega
    have := hraw.2.2.2.1 s hspos; omega

private theorem exists_snd_natAbs {n : ℕ} {ω : Fin n → ℤ × ℤ} (hω : IsTypeBRGWordFirst ω)
    (t : Fin n) {d : ℕ} (hd : d < (ω t).2.natAbs) :
    ∃ s : Fin n, (ω s).1 = (ω t).1 ∧ (ω s).2.natAbs = (ω t).2.natAbs - d := by
  induction d with | zero => exact ⟨t, rfl, rfl⟩ | succ d ih =>
    rcases ih (by omega) with ⟨v, hv1, hv2⟩
    rcases hω.exists_pred_of_one_lt (t := v) (by omega) with ⟨s, hs1, hs2⟩
    exact ⟨s, hs1.trans hv1, by omega⟩

private theorem snd_natAbs_le_of_last_ne {n : ℕ} {ω : Fin (n + 1) → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) {s : Fin n}
    (hne : (ω s.castSucc).1.natAbs ≠ (ω (Fin.last n)).1.natAbs) :
    (ω s.castSucc).2.natAbs ≤ n := by
  have hsub : Finset.Icc 1 (ω s.castSucc).2.natAbs ⊆
      Finset.univ.image (fun w : Fin n ↦ (ω w.castSucc).2.natAbs) := fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨_, hm2⟩
    rcases exists_snd_natAbs hω s.castSucc (d := (ω s.castSucc).2.natAbs - m) (by omega) with
      ⟨u, hu1, hu2⟩
    obtain ⟨w, rfl⟩ := Fin.exists_castSucc_eq (i := u).mpr fun heq ↦
      hne (by rw [← congrArg Int.natAbs hu1, heq])
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, by omega⟩
  simpa using (Finset.card_le_card hsub).trans Finset.card_image_le

private def absExpand (y : ℤ) : ℤ := if 0 ≤ y then y + 1 else y - 1
private def absShrink (y : ℤ) : ℤ := if 0 ≤ y then y - 1 else y + 1
private lemma absExpand_natAbs (y : ℤ) : (absExpand y).natAbs = y.natAbs + 1 := by
  dsimp [absExpand]; split_ifs <;> omega
private lemma absShrink_natAbs {y : ℤ} (h : 1 < y.natAbs) : (absShrink y).natAbs = y.natAbs - 1 :=
  by dsimp [absShrink]; split_ifs <;> omega
private lemma absShrink_absExpand (y : ℤ) : absShrink (absExpand y) = y := by
  dsimp [absExpand, absShrink]; split_ifs <;> omega
private lemma absExpand_absShrink {y : ℤ} (h : 1 < y.natAbs) : absExpand (absShrink y) = y := by
  dsimp [absExpand, absShrink]; split_ifs <;> omega
private lemma eq_pred_of_abs {m : ℕ} (ω : Fin m → ℤ × ℤ) (t s : Fin m)
    (h1 : (ω t).1 = (ω s).1) (h2 : (ω t).2.natAbs = (ω s).2.natAbs - 1)
    (hs : 1 ≤ (ω s).2.natAbs) : ω t = ((ω s).1, ((ω s).2.natAbs : ℤ) - 1) ∨
      ω t = ((ω s).1, -(((ω s).2.natAbs : ℤ) - 1)) := by
  rcases Int.natAbs_eq (ω t).2 with hp | hp <;> [left; right] <;> exact Prod.ext h1 (by omega)

private def dropLastShift {n : ℕ} (ω : Fin (n + 1) → ℤ × ℤ) (s : Fin n) : ℤ × ℤ :=
  if (ω s.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs ∧
      (ω (Fin.last n)).2.natAbs < (ω s.castSucc).2.natAbs then
    ((ω s.castSucc).1, absShrink (ω s.castSucc).2) else ω s.castSucc
private lemma dropLastShift_fst {n : ℕ} (ω : Fin (n + 1) → ℤ × ℤ) (s : Fin n) :
    (dropLastShift ω s).1 = (ω s.castSucc).1 := by dsimp [dropLastShift]; split_ifs <;> rfl
private lemma dropLastShift_snd_natAbs {n : ℕ} {ω : Fin (n + 1) → ℤ × ℤ}
    (ha : 1 ≤ (ω (Fin.last n)).2.natAbs) (s : Fin n) : (dropLastShift ω s).2.natAbs =
      if (ω s.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs ∧ (ω (Fin.last n)).2.natAbs <
        (ω s.castSucc).2.natAbs then (ω s.castSucc).2.natAbs - 1 else (ω s.castSucc).2.natAbs := by
  dsimp [dropLastShift]; split_ifs with h <;> [exact absShrink_natAbs (lt_of_le_of_lt ha h.2); rfl]

private def insertNewMax {n : ℕ} (sgn : ℤ) (ω₀ : Fin n → ℤ × ℤ) : Fin (n + 1) → ℤ × ℤ :=
  Fin.snoc ω₀ (sgn * ((Finset.univ.sup (fun s : Fin n ↦ (ω₀ s).1.natAbs) + 1 : ℕ) : ℤ), 1)
private lemma insertNewMax_castSucc {n : ℕ} (sgn : ℤ) (ω₀ : Fin n → ℤ × ℤ) (s : Fin n) :
    insertNewMax sgn ω₀ s.castSucc = ω₀ s := Fin.snoc_castSucc ..
private lemma insertNewMax_last {n : ℕ} (sgn : ℤ) (ω₀ : Fin n → ℤ × ℤ) :
    insertNewMax sgn ω₀ (Fin.last n) = (sgn *
      ((Finset.univ.sup (fun s : Fin n ↦ (ω₀ s).1.natAbs) + 1 : ℕ) : ℤ), 1) := Fin.snoc_last ..

private def insertShift {n : ℕ} (ω₀ : Fin n → ℤ × ℤ) (u : Fin n) (b : Bool) :
    Fin (n + 1) → ℤ × ℤ :=
  Fin.snoc (fun s : Fin n ↦ if (ω₀ s).1.natAbs = (ω₀ u).1.natAbs ∧
      (ω₀ u).2.natAbs < (ω₀ s).2.natAbs then ((ω₀ s).1, absExpand (ω₀ s).2) else ω₀ s)
    ((ω₀ u).1, if b then -(((ω₀ u).2.natAbs + 1 : ℕ) : ℤ) else (((ω₀ u).2.natAbs + 1 : ℕ) : ℤ))
private lemma insertShift_castSucc {n : ℕ} (ω₀ : Fin n → ℤ × ℤ) (u : Fin n) (b : Bool) (s : Fin n) :
    insertShift ω₀ u b s.castSucc = if (ω₀ s).1.natAbs = (ω₀ u).1.natAbs ∧
      (ω₀ u).2.natAbs < (ω₀ s).2.natAbs then ((ω₀ s).1, absExpand (ω₀ s).2) else ω₀ s :=
  Fin.snoc_castSucc ..
private lemma insertShift_last {n : ℕ} (ω₀ : Fin n → ℤ × ℤ) (u : Fin n) (b : Bool) :
    insertShift ω₀ u b (Fin.last n) = ((ω₀ u).1, if b then -(((ω₀ u).2.natAbs + 1 : ℕ) : ℤ)
      else (((ω₀ u).2.natAbs + 1 : ℕ) : ℤ)) := Fin.snoc_last ..
private lemma insertShift_fst {n : ℕ} (ω₀ : Fin n → ℤ × ℤ) (u : Fin n) (b : Bool) (s : Fin n) :
    (insertShift ω₀ u b s.castSucc).1 = (ω₀ s).1 := by rw [insertShift_castSucc]; split_ifs <;> rfl
private lemma insertShift_snd_natAbs {n : ℕ} (ω₀ : Fin n → ℤ × ℤ) (u : Fin n) (b : Bool)
    (s : Fin n) : (insertShift ω₀ u b s.castSucc).2.natAbs = if (ω₀ s).1.natAbs =
      (ω₀ u).1.natAbs ∧ (ω₀ u).2.natAbs < (ω₀ s).2.natAbs then (ω₀ s).2.natAbs + 1 else
      (ω₀ s).2.natAbs := by rw [insertShift_castSucc]; split_ifs <;> [exact absExpand_natAbs _; rfl]
private lemma insertShift_last_snd_natAbs {n : ℕ} (ω₀ : Fin n → ℤ × ℤ) (u : Fin n) (b : Bool) :
    (insertShift ω₀ u b (Fin.last n)).2.natAbs = (ω₀ u).2.natAbs + 1 := by
  rw [insertShift_last]; cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]

private lemma sup_filter_lt_castSucc_congr {n : ℕ} {f : Fin (n + 1) → ℕ} {g : Fin n → ℕ}
    (h : ∀ s : Fin n, f s.castSucc = g s) (s : Fin n) :
    (Finset.univ.filter (· < s.castSucc)).sup f = (Finset.univ.filter (· < s)).sup g := by
  rw [show Finset.univ.filter (· < s.castSucc) = (Finset.univ.filter (· < s)).image Fin.castSucc
    from by ext t; induction t using Fin.lastCases <;>
      simp [Fin.not_lt.mpr (Fin.le_last _), Fin.castSucc_lt_castSucc_iff], Finset.sup_image]
  exact Finset.sup_congr rfl fun v _ ↦ h v
private lemma sup_filter_lt_last_congr {n : ℕ} {f : Fin (n + 1) → ℕ} {g : Fin n → ℕ}
    (h : ∀ s : Fin n, f s.castSucc = g s) :
    (Finset.univ.filter (· < Fin.last n)).sup f = Finset.univ.sup g := by
  rw [show Finset.univ.filter (· < Fin.last n) = Finset.univ.image Fin.castSucc from by
    ext t; induction t using Fin.lastCases <;> simp [Fin.castSucc_lt_last], Finset.sup_image]
  exact Finset.sup_congr rfl fun v _ ↦ h v
private lemma card_filter_fin_succ {n : ℕ} (P : Fin (n + 1) → Prop) [DecidablePred P] :
    #{t : Fin (n + 1) | P t} = #{s : Fin n | P s.castSucc} + (if P (Fin.last n) then 1 else 0) :=
  by rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
private lemma card_filter_lt_fin_succ {n : ℕ} (R : Fin (n + 1) → Fin (n + 1) → Prop)
    [DecidableRel R] : #{p : Fin (n + 1) × Fin (n + 1) | p.1 < p.2 ∧ R p.1 p.2} =
      #{p : Fin n × Fin n | p.1 < p.2 ∧ R p.1.castSucc p.2.castSucc} +
        #{s : Fin n | R s.castSucc (Fin.last n)} := by
  classical
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun j _ ↦ ite_else fun h ↦
      Fin.not_lt.mpr (Fin.le_last j) h.1), add_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [Fin.sum_univ_castSucc]; exact congr_arg₂ (· + ·)
      (Finset.sum_congr rfl fun _ _ ↦ if_congr (by simp [Fin.castSucc_lt_castSucc_iff]) rfl rfl)
      (if_congr (by simp [Fin.castSucc_lt_last]) rfl rfl)
private lemma dropLastShift_eq_init_of_snd_eq_one {n : ℕ} {ω : Fin (n + 1) → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) (h1 : (ω (Fin.last n)).2 = 1) : dropLastShift ω = Fin.init ω := by
  have heq := ((hω.snd_natAbs_eq_one_iff (Fin.last n)).mp (by simp [h1])).2
  funext s; dsimp only [dropLastShift, Fin.init]
  have := Finset.le_sup (s := Finset.univ.filter (· < Fin.last n)) (f := fun v ↦ (ω v).1.natAbs)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last s⟩)
  exact ite_else fun h ↦ by omega

private theorem isTypeBRGWordFirst_dropLastShift {n : ℕ} {ω : Fin (n + 1) → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) : IsTypeBRGWordFirst (dropLastShift ω) := by
  have hraw := isTypeBRGWordFirst_iff.mp hω; have ha2_pos := (hraw.1 (Fin.last n)).2.2.1
  have hfst := dropLastShift_fst ω; have hsnd := dropLastShift_snd_natAbs ha2_pos
  have hlast_gt1 : ∀ s : Fin n, (ω s.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs →
      1 < (ω (Fin.last n)).2.natAbs := fun s hs ↦ by_contra fun hle1 ↦ by
    have hmax := ((hω.snd_natAbs_eq_one_iff (Fin.last n)).mp (by omega)).2
    have := Finset.le_sup (s := Finset.univ.filter (· < Fin.last n)) (f := fun t ↦ (ω t).1.natAbs)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last s⟩); omega
  have hsup : ∀ s : Fin n, (Finset.univ.filter (· < s)).sup (fun v ↦ (dropLastShift ω v).1.natAbs) =
      (Finset.univ.filter (· < s.castSucc)).sup (fun v ↦ (ω v).1.natAbs) :=
    fun s ↦ (sup_filter_lt_castSucc_congr (fun v ↦ (congrArg Int.natAbs (hfst v)).symm) s).symm
  have hne_last : ∀ v : Fin n, (ω v.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs →
      (ω v.castSucc).2.natAbs ≠ (ω (Fin.last n)).2.natAbs :=
    fun v h1 h2 ↦ (Fin.castSucc_lt_last v).ne (hraw.2.1 (Prod.ext h1 h2))
  refine isTypeBRGWordFirst_iff.mpr ⟨fun s ↦ ?_, fun s t heq ↦ ?_, fun h0 ↦ ?_,
    fun s hs ↦ by rw [hfst, hsup]; exact hraw.2.2.2.1 s.castSucc hs, fun s hs heq ↦ ?_,
    fun s hs hle ↦ ?_⟩
  · have hb := hraw.1 s.castSucc
    refine ⟨hfst s ▸ hb.1, hfst s ▸ le_trans (fst_natAbs_le_idx_add_one hω s.castSucc) s.isLt,
      by rw [hsnd]; split_ifs <;> omega, ?_⟩
    by_cases hsame : (ω s.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs
    · have := hne_last s hsame; have := (hraw.1 (Fin.last n)).2.2.2; rw [hsnd]
      split_ifs with h <;> [have := hb.2.2.2; simp only [hsame, true_and, not_lt] at h] <;> omega
    · rw [hsnd, ite_else fun h ↦ hsame h.1]; exact snd_natAbs_le_of_last_ne hω hsame
  · simp only [Prod.mk.injEq, hfst, hsnd] at heq
    have h2eq : (ω s.castSucc).2.natAbs = (ω t.castSucc).2.natAbs := by
      have := hne_last s; have := hne_last t; have h2 := heq.2; split_ifs at h2 <;> omega
    exact Fin.castSucc_injective n (hraw.2.1 (Prod.ext heq.1 h2eq))
  · let z : Fin n := ⟨0, h0⟩; have h0eq := hraw.2.2.1 (Nat.zero_lt_succ n)
    have h2 : (ω z.castSucc).2 = 1 := by rcases h0eq with h | h <;> exact congrArg Prod.snd h
    have hdrop : dropLastShift ω z = ω z.castSucc := ite_else fun h ↦ by
      have : (ω z.castSucc).2.natAbs = 1 := by simp [h2]
      omega
    simpa [z, hdrop] using h0eq
  · rw [hfst, hsup] at heq; have h1 := hraw.2.2.2.2.1 s.castSucc hs heq
    dsimp [dropLastShift]; split_ifs with h <;> [have := hlast_gt1 s h.1; exact h1]; omega
  · rw [hfst, hsup] at hle
    have hgt1 : 1 < (ω s.castSucc).2.natAbs := by
      have : (ω s.castSucc).2.natAbs ≠ 1 :=
        fun h1 ↦ by have := ((hω.snd_natAbs_eq_one_iff s.castSucc).mp h1).2; omega
      have := (hraw.1 s.castSucc).2.2.1; omega
    rcases hω.exists_pred_of_one_lt hgt1 with ⟨v', hv1, hv2⟩
    by_cases hsh : (ω s.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs ∧
        (ω (Fin.last n)).2.natAbs < (ω s.castSucc).2.natAbs
    · have ha_gt1 := hlast_gt1 s hsh.1
      have hs0 : (dropLastShift ω s).2.natAbs = (ω s.castSucc).2.natAbs - 1 := by
        rw [hsnd, ite_then hsh]
      rcases eq_or_lt_of_le (show (ω (Fin.last n)).2.natAbs ≤ (dropLastShift ω s).2.natAbs by
          omega) with ha_eq | ha_lt
      · rcases hω.exists_pred_of_one_lt ha_gt1 with ⟨u', hu1, hu2⟩
        obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq (i := u').mpr fun h ↦ by rw [h] at hu2; omega
        exact ⟨u, eq_pred_of_abs (dropLastShift ω) u s
          (by rw [hfst, hfst, hu1]; exact (hω.fst_eq_of_natAbs_eq hsh.1).symm)
          (by rw [hsnd, ite_else (by omega)]; omega) (by omega)⟩
      · obtain ⟨v, rfl⟩ := Fin.exists_castSucc_eq (i := v').mpr fun h ↦ by rw [h] at hv2; omega
        exact ⟨v, eq_pred_of_abs (dropLastShift ω) v s (by rw [hfst, hfst, hv1])
          (by rw [hsnd, ite_then ⟨by rw [hv1, hsh.1], by omega⟩]; omega) (by omega)⟩
    · obtain ⟨v, rfl⟩ := Fin.exists_castSucc_eq (i := v').mpr fun h ↦
        hsh ⟨by rw [← hv1, h], by rw [h] at hv2; omega⟩
      have hne_s := hne_last s; have hv1a := congrArg Int.natAbs hv1
      exact ⟨v, eq_pred_of_abs (dropLastShift ω) v s (by rw [hfst, hfst, hv1])
        (by rw [hsnd, hsnd, ite_else hsh, ite_else fun h ↦ hsh ⟨hv1a ▸ h.1, by
          have := hne_s (hv1a ▸ h.1); omega⟩]; omega) (by rw [hsnd, ite_else hsh]; omega)⟩

private theorem isTypeBRGWordFirst_insertNewMax {n : ℕ} {sgn : ℤ} (hsgn : sgn = -1 ∨ sgn = 1)
    {ω₀ : Fin n → ℤ × ℤ} (hω₀ : IsTypeBRGWordFirst ω₀) :
    IsTypeBRGWordFirst (insertNewMax sgn ω₀) := by
  have hraw := isTypeBRGWordFirst_iff.mp hω₀
  have hM := Finset.sup_le (s := Finset.univ) fun s _ ↦ (hraw.1 s).2.1
  have ha1 : (insertNewMax sgn ω₀ (Fin.last n)).1.natAbs =
      Finset.univ.sup (fun s : Fin n ↦ (ω₀ s).1.natAbs) + 1 := by
    rw [insertNewMax_last, Int.natAbs_mul,
      show sgn.natAbs = 1 by rcases hsgn with rfl | rfl <;> rfl, one_mul, Int.natAbs_natCast]
  have hfa (v : Fin n) : (insertNewMax sgn ω₀ v.castSucc).1.natAbs = (ω₀ v).1.natAbs :=
    congrArg (Int.natAbs ∘ Prod.fst) (insertNewMax_castSucc sgn ω₀ v)
  have hsup_l := sup_filter_lt_last_congr (f := fun v ↦ (insertNewMax sgn ω₀ v).1.natAbs) hfa
  have hsup_c := sup_filter_lt_castSucc_congr (f := fun v ↦ (insertNewMax sgn ω₀ v).1.natAbs) hfa
  have hne : ∀ i : Fin n, (insertNewMax sgn ω₀ (Fin.last n)).1.natAbs ≠
      (insertNewMax sgn ω₀ i.castSucc).1.natAbs := fun i h ↦ by
    rw [ha1, hfa] at h
    have := Finset.le_sup (f := fun v : Fin n ↦ (ω₀ v).1.natAbs) (Finset.mem_univ i); omega
  refine isTypeBRGWordFirst_iff.mpr ⟨Fin.lastCases
      (by rw [ha1, insertNewMax_last]; dsimp only; simp only [Int.natAbs_one]; omega)
      (fun s ↦ by rw [insertNewMax_castSucc]; have := hraw.1 s; omega),
    fun t₁ t₂ h ↦ by
      induction t₁ using Fin.lastCases <;> induction t₂ using Fin.lastCases
      · rfl
      · exact absurd (congrArg Prod.fst h) (hne _)
      · exact absurd (congrArg Prod.fst h).symm (hne _)
      · exact congrArg Fin.castSucc (hraw.2.1 (by simpa [insertNewMax_castSucc] using h)),
    fun _ ↦ by cases n with
      | zero => rw [show (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = Fin.last 0 from rfl,
          insertNewMax_last]; rcases hsgn with rfl | rfl <;> [right; left] <;> simp
      | succ n => exact hraw.2.2.1 (Nat.zero_lt_succ n),
    Fin.lastCases (fun _ ↦ by rw [hsup_l, ha1])
      (fun s hs ↦ by rw [hsup_c, insertNewMax_castSucc]; exact hraw.2.2.2.1 s hs),
    Fin.lastCases (fun _ _ ↦ by rw [insertNewMax_last]) (fun s hs heq ↦ by
      rw [hsup_c] at heq; rw [insertNewMax_castSucc] at heq ⊢; exact hraw.2.2.2.2.1 s hs heq),
    Fin.lastCases (fun _ hle ↦ by rw [hsup_l, ha1] at hle; omega) (fun s hs hle ↦ by
      rw [hsup_c] at hle; rw [insertNewMax_castSucc] at hle
      rcases hraw.2.2.2.2.2 s hs hle with ⟨v, hv⟩
      exact ⟨v.castSucc, by simpa [insertNewMax_castSucc] using hv⟩)⟩

private theorem isTypeBRGWordFirst_insertShift {n : ℕ} {ω₀ : Fin n → ℤ × ℤ}
    (hω₀ : IsTypeBRGWordFirst ω₀) (u : Fin n) (b : Bool) :
    IsTypeBRGWordFirst (insertShift ω₀ u b) := by
  have hraw := isTypeBRGWordFirst_iff.mp hω₀; have hu := hraw.1 u
  have hfst := insertShift_fst ω₀ u b; have hsnd := insertShift_snd_natAbs ω₀ u b
  have hlast := insertShift_last_snd_natAbs ω₀ u b
  have hfa (v : Fin n) : (insertShift ω₀ u b v.castSucc).1.natAbs = (ω₀ v).1.natAbs :=
    congrArg Int.natAbs (hfst v)
  have hsup_l := sup_filter_lt_last_congr (f := fun v ↦ (insertShift ω₀ u b v).1.natAbs) hfa
  have hsup_c := sup_filter_lt_castSucc_congr (f := fun v ↦ (insertShift ω₀ u b v).1.natAbs) hfa
  have hne : ∀ i : Fin n, ((insertShift ω₀ u b (Fin.last n)).1.natAbs,
      (insertShift ω₀ u b (Fin.last n)).2.natAbs) ≠
      ((insertShift ω₀ u b i.castSucc).1.natAbs, (insertShift ω₀ u b i.castSucc).2.natAbs) :=
    fun i h ↦ by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2
      rw [hfst, insertShift_last] at h1; rw [hsnd, hlast] at h2; split_ifs at h2 <;> omega
  refine isTypeBRGWordFirst_iff.mpr ⟨Fin.lastCases
      (by rw [hlast, insertShift_last]; exact ⟨hu.1, by omega, by omega, by omega⟩)
      (fun s ↦ by have hb := hraw.1 s; rw [hfst, hsnd]; split_ifs <;> omega),
    fun t₁ t₂ heq ↦ by
      induction t₁ using Fin.lastCases with
      | last => induction t₂ using Fin.lastCases with
        | last => rfl | cast _ => exact absurd heq (hne _)
      | cast i => induction t₂ using Fin.lastCases with
        | last => exact absurd heq.symm (hne _)
        | cast j =>
          simp only [Prod.mk.injEq, hfst, hsnd] at heq
          have h2eq : (ω₀ i).2.natAbs = (ω₀ j).2.natAbs := by
            have h2 := heq.2; split_ifs at h2 <;> omega
          exact congrArg Fin.castSucc (hraw.2.1 (Prod.ext heq.1 h2eq)),
    fun _ ↦ by
      let z : Fin n := ⟨0, u.pos⟩; have hz := hraw.2.2.1 u.pos
      have h1 : (ω₀ z).2.natAbs = 1 := by rcases hz with h | h <;> simp [z, h]
      rw [show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = z.castSucc from rfl, insertShift_castSucc,
        ite_else fun h ↦ by change _ ∧ (ω₀ u).2.natAbs < (ω₀ z).2.natAbs at h; omega]; exact hz,
    Fin.lastCases (fun _ ↦ by
      rw [hsup_l, insertShift_last]
      exact le_trans (Finset.le_sup (f := fun v : Fin n ↦ (ω₀ v).1.natAbs) (Finset.mem_univ u))
        (Nat.le_succ _)) (fun s ht ↦ by rw [hsup_c, hfa]; exact hraw.2.2.2.1 s ht),
    Fin.lastCases (fun _ heq ↦ by
        rw [hsup_l, insertShift_last] at heq
        have := Finset.le_sup (f := fun v : Fin n ↦ (ω₀ v).1.natAbs) (Finset.mem_univ u); omega)
      (fun s ht heq ↦ by
        rw [hsup_c, hfa] at heq; have hs1 := hraw.2.2.2.2.1 s ht heq
        rw [insertShift_castSucc, ite_else fun h ↦ by
          have : (ω₀ s).2.natAbs = 1 := by simp [hs1]
          change _ ∧ (ω₀ u).2.natAbs < (ω₀ s).2.natAbs at h; omega]; exact hs1),
    Fin.lastCases (fun _ _ ↦ ⟨u.castSucc, eq_pred_of_abs (insertShift ω₀ u b) u.castSucc
        (Fin.last n) (by rw [hfst, insertShift_last])
        (by rw [hsnd, ite_else (by omega), hlast]; omega) (by omega)⟩)
      (fun s ht hle ↦ by
        rw [hsup_c, hfa] at hle; rcases hraw.2.2.2.2.2 s ht hle with ⟨v, hv⟩
        have hs2 := (hraw.1 s).2.2.1
        have hv1 : (ω₀ v).1 = (ω₀ s).1 := by rcases hv with h | h <;> simp [h]
        have hv2 : (ω₀ v).2.natAbs = (ω₀ s).2.natAbs - 1 := by
          rcases hv with h | h <;> (rw [h]; dsimp only; omega)
        by_cases hsh : (ω₀ s).1.natAbs = (ω₀ u).1.natAbs ∧ (ω₀ u).2.natAbs < (ω₀ s).2.natAbs
        · have hs_abs : (insertShift ω₀ u b s.castSucc).2.natAbs = (ω₀ s).2.natAbs + 1 := by
            rw [hsnd, ite_then hsh]
          rcases eq_or_lt_of_le (show (ω₀ u).2.natAbs + 1 ≤ (ω₀ s).2.natAbs by omega) with hm | hm
          · exact ⟨Fin.last n, eq_pred_of_abs (insertShift ω₀ u b) (Fin.last n) s.castSucc
              (by rw [hfst, insertShift_last]; exact hω₀.fst_eq_of_natAbs_eq hsh.1.symm)
              (by rw [hlast, hs_abs]; omega) (by omega)⟩
          · exact ⟨v.castSucc, eq_pred_of_abs (insertShift ω₀ u b) v.castSucc s.castSucc
              (by rw [hfst, hfst, hv1])
              (by rw [hsnd, hs_abs, ite_then ⟨by rw [hv1, hsh.1], by omega⟩]; omega) (by omega)⟩
        · exact ⟨v.castSucc, eq_pred_of_abs (insertShift ω₀ u b) v.castSucc s.castSucc
            (by rw [hfst, hfst, hv1]) (by rw [hsnd, hsnd, ite_else hsh, ite_else fun h ↦ hsh
              ⟨by rw [← h.1, hv1], by omega⟩]; omega) (by rw [hsnd, ite_else hsh]; exact hs2)⟩)⟩

private lemma dropLastShift_insertShift {n : ℕ} {ω₀ : Fin n → ℤ × ℤ} (u : Fin n) (b : Bool) :
    dropLastShift (insertShift ω₀ u b) = ω₀ := by
  funext s; dsimp only [dropLastShift]; rw [insertShift_last_snd_natAbs, insertShift_last,
    insertShift_castSucc]
  by_cases hc : (ω₀ s).1.natAbs = (ω₀ u).1.natAbs ∧ (ω₀ u).2.natAbs < (ω₀ s).2.natAbs
  · rw [ite_then hc, ite_then ⟨hc.1, by dsimp; rw [absExpand_natAbs]; omega⟩, absShrink_absExpand]
  · rw [ite_else hc]; exact ite_else fun h ↦ hc ⟨h.1, by omega⟩

private lemma insertShift_dropLastShift {n : ℕ} {ω : Fin (n + 1) → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) (hgt : 1 < (ω (Fin.last n)).2.natAbs) :
    ∃ (u : Fin n) (b : Bool), insertShift (dropLastShift ω) u b = ω := by
  have hraw := isTypeBRGWordFirst_iff.mp hω
  rcases hω.exists_pred_of_one_lt hgt with ⟨u', hu1, hu2⟩
  obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq (i := u').mpr fun heq ↦ by rw [heq] at hu2; omega
  have hu_drop : dropLastShift ω u = ω u.castSucc := ite_else fun h ↦ by omega
  refine ⟨u, decide ((ω (Fin.last n)).2 < 0), funext (Fin.lastCases ?_ fun s ↦ ?_)⟩
  · rw [insertShift_last, hu_drop, hu1, hu2]; exact Prod.ext rfl
      (by by_cases hneg : (ω (Fin.last n)).2 < 0 <;> simp [hneg] <;> omega)
  · rw [insertShift_castSucc, hu_drop, hu1, hu2]
    by_cases hc : (ω s.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs ∧
        (ω (Fin.last n)).2.natAbs < (ω s.castSucc).2.natAbs
    · rw [show dropLastShift ω s = ((ω s.castSucc).1, absShrink (ω s.castSucc).2) from ite_then hc]
      dsimp only; rw [ite_then ⟨hc.1, by rw [absShrink_natAbs (by omega)]; omega⟩,
        absExpand_absShrink (by omega)]
    · have hs_ne : (ω s.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs →
          (ω s.castSucc).2.natAbs ≠ (ω (Fin.last n)).2.natAbs :=
        fun h1 h2 ↦ (Fin.castSucc_lt_last s).ne (hraw.2.1 (Prod.ext h1 h2))
      rw [show dropLastShift ω s = ω s.castSucc from ite_else hc]
      exact ite_else fun h ↦ hc ⟨h.1, by have := hs_ne h.1; omega⟩

private lemma negLabels_insertNewMax {n : ℕ} {sgn : ℤ} (hsgn : sgn = -1 ∨ sgn = 1)
    {ω₀ : Fin n → ℤ × ℤ} (hω₀ : IsTypeBRGWordFirst ω₀) :
    typeBRGWordFirstNegLabels (insertNewMax sgn ω₀) =
      typeBRGWordFirstNegLabels ω₀ + (if sgn < 0 then 1 else 0) := by
  rw [(isTypeBRGWordFirst_insertNewMax hsgn hω₀).typeBRGWordFirstNegLabels_eq_card_filter,
    hω₀.typeBRGWordFirstNegLabels_eq_card_filter, card_filter_fin_succ]
  congr 1; · congr 1; ext s; simp [insertNewMax_castSucc]
  · rw [insertNewMax_last]; rcases hsgn with rfl | rfl <;> simp <;> omega

private lemma negLabels_insertShift {n : ℕ} {ω₀ : Fin n → ℤ × ℤ} (hω₀ : IsTypeBRGWordFirst ω₀)
    (u : Fin n) (b : Bool) :
    typeBRGWordFirstNegLabels (insertShift ω₀ u b) = typeBRGWordFirstNegLabels ω₀ := by
  have hraw := isTypeBRGWordFirst_iff.mp hω₀
  rw [(isTypeBRGWordFirst_insertShift hω₀ u b).typeBRGWordFirstNegLabels_eq_card_filter,
    hω₀.typeBRGWordFirstNegLabels_eq_card_filter, card_filter_fin_succ, ite_else (by
      rw [insertShift_last]; have := (hraw.1 u).2.2.1; rintro ⟨_, h2⟩; split_ifs at h2 <;> omega),
    add_zero]
  congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, insertShift_castSucc]
  have hs0 := (hraw.1 s).2.2.1; split_ifs
  · have hne : absExpand (ω₀ s).2 ≠ 1 := by dsimp [absExpand]; split_ifs <;> omega
    have := (hraw.1 u).2.2.1; simp [hne, show (ω₀ s).2 ≠ 1 by omega]
  · rfl

private lemma finv_insertNewMax {n : ℕ} {sgn : ℤ} (hsgn : sgn = -1 ∨ sgn = 1)
    {ω₀ : Fin n → ℤ × ℤ} : finv (insertNewMax sgn ω₀) = finv ω₀ := by
  have ha1 : (insertNewMax sgn ω₀ (Fin.last n)).1.natAbs =
      Finset.univ.sup (fun s : Fin n ↦ (ω₀ s).1.natAbs) + 1 := by
    rw [insertNewMax_last, Int.natAbs_mul,
      show sgn.natAbs = 1 by rcases hsgn with rfl | rfl <;> rfl, one_mul, Int.natAbs_natCast]
  have hinv : invB (insertNewMax sgn ω₀) = invB ω₀ := by
    rw [invB_def, invB_def, card_filter_lt_fin_succ (R := fun i j ↦
        absLexLT (insertNewMax sgn ω₀ j) (insertNewMax sgn ω₀ i)), show #{s : Fin n |
        absLexLT (insertNewMax sgn ω₀ (Fin.last n)) (insertNewMax sgn ω₀ s.castSucc)} = 0 from
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ habs ↦ by
        have hle := (absLexLT_iff.mp habs).1; rw [absLexLE_iff, ha1, insertNewMax_castSucc] at hle
        have := Finset.le_sup (f := fun v : Fin n ↦ (ω₀ v).1.natAbs) (Finset.mem_univ s); omega),
      add_zero]; congr 1; ext p; simp [insertNewMax_castSucc]
  rw [finv_def, finv_def, hinv, negStat_def, negStat_def, card_filter_fin_succ,
    show (insertNewMax sgn ω₀ (Fin.last n)).2 = 1 by rw [insertNewMax_last],
    ite_else (by omega)]; simp [insertNewMax_castSucc]

private def rankAbove {n : ℕ} (ω₀ : Fin n → ℤ × ℤ) (u : Fin n) : ℕ :=
  #{s : Fin n | pairLexLT ((ω₀ u).1.natAbs, (ω₀ u).2.natAbs) ((ω₀ s).1.natAbs, (ω₀ s).2.natAbs)}

private lemma finv_insertShift {n : ℕ} {ω₀ : Fin n → ℤ × ℤ} (hω₀ : IsTypeBRGWordFirst ω₀)
    (u : Fin n) (b : Bool) : finv (insertShift ω₀ u b) =
      finv ω₀ + (2 * rankAbove ω₀ u + (if b then 1 else 0)) := by
  have hraw := isTypeBRGWordFirst_iff.mp hω₀
  have hω_inj := (isTypeBRGWordFirst_iff.mp (isTypeBRGWordFirst_insertShift hω₀ u b)).2.1
  let ω := insertShift ω₀ u b; have hfst := insertShift_fst ω₀ u b
  have hsnd := insertShift_snd_natAbs ω₀ u b; have hlast2 := insertShift_last_snd_natAbs ω₀ u b
  have hinv : invB ω = invB ω₀ + rankAbove ω₀ u := by
    rw [invB_def, invB_def, card_filter_lt_fin_succ (R := fun i j ↦ absLexLT (ω j) (ω i)),
      rankAbove]; congr 1
    · congr 1; ext ⟨s, t⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hst ↦ ?_
      rw [absLexLT_iff_pairLexLT_of_natAbs_ne (fun h ↦
          hst.ne (Fin.castSucc_injective n (hω_inj h)).symm),
        absLexLT_iff_pairLexLT_of_natAbs_ne (fun h ↦ hst.ne (hraw.2.1 h).symm),
        pairLexLT_iff, pairLexLT_iff, hfst, hfst, hsnd, hsnd]
      split_ifs <;> constructor <;> intro h <;> omega
    · congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [absLexLT_iff_pairLexLT_of_natAbs_ne (fun h ↦
          (Fin.castSucc_lt_last s).ne (hω_inj h).symm), pairLexLT_iff, pairLexLT_iff,
        show (ω (Fin.last n)).1.natAbs = (ω₀ u).1.natAbs by dsimp [ω]; rw [insertShift_last],
        hlast2, hfst, hsnd]; split_ifs <;> constructor <;> intro h <;> omega
  have hneg : negStat ω = negStat ω₀ + (if b then 1 else 0) := by
    rw [negStat_def, negStat_def, card_filter_fin_succ]; congr 1
    · congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ω,
        insertShift_castSucc]; split_ifs <;> [dsimp [absExpand]; rfl]; split_ifs <;> omega
    · have hlt : (ω (Fin.last n)).2 < 0 ↔ b = true := by
        dsimp only [ω]; rw [insertShift_last]; cases b <;>
          simp only [Bool.false_eq_true, ↓reduceIte, iff_false, iff_true, not_lt] <;> omega
      exact if_congr (by simp [hlt]) rfl rfl
  rw [finv_def, finv_def, hinv, hneg]; omega

private lemma sum_rankAbove_finv_q {A : Type*} [Semiring A] (q : A) {n : ℕ}
    {ω₀ : Fin n → ℤ × ℤ} (hω₀ : IsTypeBRGWordFirst ω₀) :
    1 + (∑ u : Fin n, ∑ b : Bool, q ^ (2 * rankAbove ω₀ u + (if b then 1 else 0))) =
      1 + QAnalogue.qInt q (2 * n) := by
  congr 1; have hinj_key := (isTypeBRGWordFirst_iff.mp hω₀).2.1
  let key : Fin n → ℕ × ℕ := fun u ↦ ((ω₀ u).1.natAbs, (ω₀ u).2.natAbs)
  have hlt_rank : ∀ a b : Fin n, pairLexLT (key a) (key b) → rankAbove ω₀ b < rankAbove ω₀ a :=
    fun a b hab ↦ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun s hs ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, pairLexLT_trans hab (Finset.mem_filter.mp hs).2⟩,
      fun heq ↦ by
        have hb : b ∈ Finset.univ.filter (fun s ↦ pairLexLT (key a) (key s)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
        rw [← heq] at hb; exact pairLexLT_irrefl _ (Finset.mem_filter.mp hb).2⟩)
  have hinj_rank : Function.Injective (rankAbove ω₀) := fun u v huv ↦ by_contra fun hne ↦ by
    have hneq : (key u).1 ≠ (key v).1 ∨ (key u).2 ≠ (key v).2 :=
      by_contra fun h ↦ by push Not at h; exact hne (hinj_key (Prod.ext h.1 h.2))
    rcases pairLexLE_total (key u) (key v) with hle | hle <;> rw [pairLexLE_iff] at hle
    · have := hlt_rank u v (pairLexLT_iff.mpr (by rcases hneq with h1 | h2 <;> omega)); omega
    · have := hlt_rank v u (pairLexLT_iff.mpr (by rcases hneq with h1 | h2 <;> omega)); omega
  have hlt_n : ∀ u : Fin n, rankAbove ω₀ u < n := fun u ↦ by
    simpa [rankAbove, key] using Finset.card_lt_card
      (s := Finset.univ.filter fun s : Fin n ↦ pairLexLT (key u) (key s)) (t := Finset.univ)
      (Finset.ssubset_univ_iff.mpr fun h ↦ pairLexLT_irrefl (key u)
        (Finset.mem_filter.mp (Finset.eq_univ_iff_forall.mp h u)).2)
  have himage : (Finset.univ : Finset (Fin n)).image (rankAbove ω₀) = Finset.range n :=
    Finset.eq_of_subset_of_card_le (fun _ hℓ ↦ by
        rcases Finset.mem_image.mp hℓ with ⟨u, _, rfl⟩; exact Finset.mem_range.mpr (hlt_n u))
      (by rw [Finset.card_image_of_injective _ hinj_rank, Finset.card_univ, Fintype.card_fin,
        Finset.card_range])
  simp_rw [show ∀ ℓ : ℕ, (∑ b : Bool, q ^ (2 * ℓ + (if b then 1 else 0))) =
      q ^ (2 * ℓ) + q ^ (2 * ℓ + 1) from fun ℓ ↦ by simp [add_comm (q ^ (2 * ℓ + 1))]]
  rw [← Finset.sum_image (f := fun ℓ ↦ q ^ (2 * ℓ) + q ^ (2 * ℓ + 1))
    (fun _ _ _ _ h ↦ hinj_rank h), himage]
  clear hinj_key hlt_n hlt_rank hinj_rank himage key ω₀ hω₀
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      QAnalogue.qInt_succ, QAnalogue.qInt_succ, add_assoc]

private lemma pow_mul_one_add_qInt {A : Type*} [Semiring A] (q : A) (e m : ℕ) :
    q ^ e * (1 + QAnalogue.qInt q m) = (1 + QAnalogue.qInt q m) * q ^ e := by
  rw [mul_add, add_mul, mul_one, one_mul, QAnalogue.qInt_def, Finset.mul_sum, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_add, ← pow_add, add_comm]

private lemma insertNewMax_init_eq {n : ℕ} {ω : Fin (n + 1) → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) {sgn : ℤ} (hsgn : sgn = -1 ∨ sgn = 1)
    (h1 : (ω (Fin.last n)).2 = 1) (hiff : sgn < 0 ↔ (ω (Fin.last n)).1 < 0) :
    insertNewMax sgn (Fin.init ω) = ω := by
  have hmax := ((hω.snd_natAbs_eq_one_iff (Fin.last n)).mp (by simp [h1])).2
  rw [sup_filter_lt_last_congr (g := fun v ↦ (Fin.init ω v).1.natAbs) (fun _ ↦ rfl)] at hmax
  refine funext (Fin.lastCases ?_ fun _ ↦ by rw [insertNewMax_castSucc]; rfl)
  rw [insertNewMax_last]; refine Prod.ext ?_ h1.symm
  have := ((isTypeBRGWordFirst_iff.mp hω).1 (Fin.last n)).1
  rcases hsgn with rfl | rfl
  · have := hiff.mp (by omega); omega
  · have := mt hiff.mpr (by omega); omega

private lemma isTypeBRRGWordFirst_insertNewMax {n r : ℕ} (hr : r ≤ n) {sgn : ℤ}
    (hsgn : sgn = -1 ∨ sgn = 1) {ω₀ : Fin n → ℤ × ℤ} (hω₀ : IsTypeBRRGWordFirst r ω₀) :
    IsTypeBRRGWordFirst r (insertNewMax sgn ω₀) := by
  rcases isTypeBRRGWordFirst_iff.mp hω₀ with ⟨hv, _, hp⟩
  exact isTypeBRRGWordFirst_iff.mpr ⟨isTypeBRGWordFirst_insertNewMax hsgn hv,
    Nat.le_succ_of_le hr, fun t ↦ (insertNewMax_castSucc sgn ω₀ (Fin.castLE hr t)).trans (hp t)⟩

private lemma isTypeBRRGWordFirst_insertShift {n r : ℕ} (hr : r ≤ n) {ω₀ : Fin n → ℤ × ℤ}
    (hω₀ : IsTypeBRRGWordFirst r ω₀) (u : Fin n) (b : Bool) :
    IsTypeBRRGWordFirst r (insertShift ω₀ u b) := by
  rcases isTypeBRRGWordFirst_iff.mp hω₀ with ⟨hv, _, hp⟩
  refine isTypeBRRGWordFirst_iff.mpr
    ⟨isTypeBRGWordFirst_insertShift hv u b, Nat.le_succ_of_le hr, fun t ↦ ?_⟩
  have hs : ω₀ (Fin.castLE hr t) = (-((t.1 : ℤ) + 1), 1) := hp t
  have hu2 := ((isTypeBRGWordFirst_iff.mp hv).1 u).2.2.1
  rw [show (⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.le_succ_of_le hr)⟩ : Fin (n + 1)) =
    (Fin.castLE hr t).castSucc from rfl, insertShift_castSucc, ite_else fun h ↦ by
      have : (ω₀ (Fin.castLE hr t)).2.natAbs = 1 := by rw [hs]; rfl
      omega]; exact hs

private lemma isTypeBRRGWordFirst_dropLastShift {n r : ℕ} (hr : r ≤ n) {ω : Fin (n + 1) → ℤ × ℤ}
    (hω : IsTypeBRRGWordFirst r ω) : IsTypeBRRGWordFirst r (dropLastShift ω) := by
  rcases isTypeBRRGWordFirst_iff.mp hω with ⟨hv, _, hp⟩
  refine isTypeBRRGWordFirst_iff.mpr ⟨isTypeBRGWordFirst_dropLastShift hv, hr, fun t ↦ ?_⟩
  have hs : ω (Fin.castLE hr t).castSucc = (-((t.1 : ℤ) + 1), 1) := hp t
  have ha2 := ((isTypeBRGWordFirst_iff.mp hv).1 (Fin.last n)).2.2.1
  dsimp only [dropLastShift]; rw [ite_else fun h ↦ by
    have : (ω (Fin.castLE hr t).castSucc).2.natAbs = 1 := by rw [hs]; rfl
    have hlt : (ω (Fin.last n)).2.natAbs < (ω (Fin.castLE hr t).castSucc).2.natAbs := h.2
    omega]; exact hs

private lemma sum_filter_last_snd_eq_one_rrg {A : Type*} [Semiring A] (q : A)
    {n r : ℕ} (hr : r ≤ n) (m k' : ℕ) (sgn : ℤ) (hsgn : sgn = -1 ∨ sgn = 1)
    (hm : m = k' + (if sgn < 0 then 1 else 0)) :
    ∑ ω ∈ (typeBRRGWordsFirst (n + 1) m r).filter
        (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧ (sgn < 0 ↔ (ω (Fin.last n)).1 < 0)), q ^ finv ω =
      qrStirlingFirstB q n k' r := by
  rw [qrStirlingFirstB_def]; refine Finset.sum_bij (fun ω _ ↦ Fin.init ω) ?_ ?_ ?_ ?_
  · intro ω hω; rcases Finset.mem_filter.mp hω with ⟨hmem, h1, hsgn_iff⟩
    rcases mem_typeBRRGWordsFirst.mp hmem with ⟨hrrg, hneg⟩
    have hv := (isTypeBRRGWordFirst_iff.mp hrrg).1
    have hdrop := isTypeBRRGWordFirst_dropLastShift hr hrrg
    rw [dropLastShift_eq_init_of_snd_eq_one hv h1] at hdrop
    refine mem_typeBRRGWordsFirst.mpr ⟨hdrop, ?_⟩
    rw [hv.typeBRGWordFirstNegLabels_eq_card_filter, card_filter_fin_succ] at hneg
    rw [(isTypeBRRGWordFirst_iff.mp hdrop).1.typeBRGWordFirstNegLabels_eq_card_filter]
    have hlast : (if (ω (Fin.last n)).1 < 0 ∧ (ω (Fin.last n)).2 = 1 then 1 else 0) =
        if sgn < 0 then 1 else 0 := by
      by_cases hs : sgn < 0 <;> [rw [ite_then ⟨hsgn_iff.mp hs, h1⟩, ite_then hs];
        rw [ite_else (fun h ↦ hs (hsgn_iff.mpr h.1)), ite_else hs]]
    change _ = k'; have : #{s : Fin n | (Fin.init ω s).1 < 0 ∧ (Fin.init ω s).2 = 1} =
        #{s : Fin n | (ω s.castSucc).1 < 0 ∧ (ω s.castSucc).2 = 1} := rfl; omega
  · intro ω₁ hω₁ ω₂ hω₂ heq
    rcases Finset.mem_filter.mp hω₁ with ⟨hm₁, h1₁, hiff₁⟩
    rcases Finset.mem_filter.mp hω₂ with ⟨hm₂, h1₂, hiff₂⟩
    rw [← insertNewMax_init_eq (isTypeBRRGWordFirst_iff.mp (mem_typeBRRGWordsFirst.mp hm₁).1).1
        hsgn h1₁ hiff₁,
      ← insertNewMax_init_eq (isTypeBRRGWordFirst_iff.mp (mem_typeBRRGWordsFirst.mp hm₂).1).1
        hsgn h1₂ hiff₂, heq]
  · intro ω₀ hω₀; rcases mem_typeBRRGWordsFirst.mp hω₀ with ⟨hrrg₀, hneg₀⟩
    have hneg := negLabels_insertNewMax hsgn (isTypeBRRGWordFirst_iff.mp hrrg₀).1
    rw [hneg₀, ← hm] at hneg
    refine ⟨insertNewMax sgn ω₀, Finset.mem_filter.mpr
      ⟨mem_typeBRRGWordsFirst.mpr ⟨isTypeBRRGWordFirst_insertNewMax hr hsgn hrrg₀, hneg⟩,
        by rw [insertNewMax_last],
        by rw [insertNewMax_last]; rcases hsgn with rfl | rfl <;> simp <;> omega⟩,
      funext fun s ↦ by dsimp [Fin.init]; rw [insertNewMax_castSucc]⟩
  · intro ω hω; rcases Finset.mem_filter.mp hω with ⟨hmem, h1, hiff⟩
    conv_lhs => rw [← insertNewMax_init_eq
      (isTypeBRRGWordFirst_iff.mp (mem_typeBRRGWordsFirst.mp hmem).1).1 hsgn h1 hiff,
      finv_insertNewMax hsgn]

private lemma qrStirlingFirstB_succ_partition {A : Type*} [Semiring A] (q : A) {n r : ℕ}
    (hr : r ≤ n) (m : ℕ) : qrStirlingFirstB q (n + 1) m r =
      (∑ ω ∈ (typeBRRGWordsFirst (n + 1) m r).filter
          (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧ (ω (Fin.last n)).1 < 0), q ^ finv ω) +
        (1 + QAnalogue.qInt q (2 * n)) * qrStirlingFirstB q n m r := by
  rw [qrStirlingFirstB_def]; let S := typeBRRGWordsFirst (n + 1) m r
  have hpart1 := (Finset.sum_filter_add_sum_filter_not S
    (fun ω ↦ (ω (Fin.last n)).2 = 1) (fun ω ↦ q ^ finv ω)).symm
  have hpart2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun ω ↦ (ω (Fin.last n)).2 = 1))
    (fun ω ↦ (ω (Fin.last n)).1 < 0) (fun ω ↦ q ^ finv ω)).symm
  simp only [Finset.filter_filter] at hpart2
  have hSb1 : ∑ ω ∈ S.filter (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧ ¬ (ω (Fin.last n)).1 < 0),
      q ^ finv ω = qrStirlingFirstB q n m r := by
    rw [show S.filter (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧ ¬ (ω (Fin.last n)).1 < 0) =
      S.filter (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧ ((1 : ℤ) < 0 ↔ (ω (Fin.last n)).1 < 0))
      from by ext ω; simp]
    exact sum_filter_last_snd_eq_one_rrg q hr m m 1 (Or.inr rfl) (by simp)
  have hSb2 : ∑ ω ∈ S.filter (fun ω ↦ (ω (Fin.last n)).2 ≠ 1), q ^ finv ω =
      ∑ ω₀ ∈ typeBRRGWordsFirst n m r, ∑ u : Fin n, ∑ b : Bool,
        q ^ (finv ω₀ + (2 * rankAbove ω₀ u + (if b then 1 else 0))) := by
    rw [show (∑ ω₀ ∈ typeBRRGWordsFirst n m r, ∑ u : Fin n, ∑ b : Bool,
        q ^ (finv ω₀ + (2 * rankAbove ω₀ u + (if b then 1 else 0)))) =
        ∑ x ∈ typeBRRGWordsFirst n m r ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ
          (Finset.univ : Finset Bool),
          q ^ (finv x.1 + (2 * rankAbove x.1 x.2.1 + (if x.2.2 then 1 else 0))) from by
      rw [Finset.sum_product]; simp only [Finset.sum_product]]
    symm; refine Finset.sum_bij (fun x _ ↦ insertShift x.1 x.2.1 x.2.2) ?_ ?_ ?_ ?_
    · rintro ⟨ω₀, u, b⟩ hx; rcases Finset.mem_product.mp hx with ⟨hx1, _⟩; dsimp only at hx1
      rcases mem_typeBRRGWordsFirst.mp hx1 with ⟨hrrg₀, hneg₀⟩
      have hv₀ := (isTypeBRRGWordFirst_iff.mp hrrg₀).1
      exact Finset.mem_filter.mpr ⟨mem_typeBRRGWordsFirst.mpr
        ⟨isTypeBRRGWordFirst_insertShift hr hrrg₀ u b, (negLabels_insertShift hv₀ u b).trans hneg₀⟩,
        by rw [insertShift_last]; have := (isTypeBRGWordFirst_iff.mp hv₀).1 u
           cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
    · rintro ⟨ω₀₁, u₁, b₁⟩ hx₁ ⟨ω₀₂, u₂, b₂⟩ _ heq
      have hv₁ := (isTypeBRRGWordFirst_iff.mp
        (mem_typeBRRGWordsFirst.mp (Finset.mem_product.mp hx₁).1).1).1
      obtain rfl : ω₀₁ = ω₀₂ := by
        simpa [dropLastShift_insertShift] using congrArg dropLastShift heq
      have h1 : (ω₀₁ u₁).1.natAbs = (ω₀₁ u₂).1.natAbs := by
        simpa [insertShift_last] using congrArg (fun ω ↦ (ω (Fin.last n)).1.natAbs) heq
      have h2 : (ω₀₁ u₁).2.natAbs + 1 = (ω₀₁ u₂).2.natAbs + 1 := by
        rw [← insertShift_last_snd_natAbs ω₀₁ u₁ b₁, ← insertShift_last_snd_natAbs ω₀₁ u₂ b₂, heq]
      obtain rfl : u₁ = u₂ := (isTypeBRGWordFirst_iff.mp hv₁).2.1 (Prod.ext h1 (Nat.succ_inj.mp h2))
      have hlast2 := congrArg (fun ω ↦ (ω (Fin.last n)).2) heq
      rw [insertShift_last, insertShift_last] at hlast2
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast2 <;>
        first | rfl | omega
    · intro ω hω; rcases Finset.mem_filter.mp hω with ⟨hmem, hne1⟩
      rcases mem_typeBRRGWordsFirst.mp hmem with ⟨hrrg, hneg⟩
      have hv := (isTypeBRRGWordFirst_iff.mp hrrg).1
      have hgt1 : 1 < (ω (Fin.last n)).2.natAbs := by
        have := ((isTypeBRGWordFirst_iff.mp hv).1 (Fin.last n)).2.2.1
        have : (ω (Fin.last n)).2.natAbs ≠ 1 :=
          fun h ↦ hne1 ((hv.snd_natAbs_eq_one_iff (Fin.last n)).mp h).1
        omega
      rcases insertShift_dropLastShift hv hgt1 with ⟨u, b, heq⟩
      have hd := isTypeBRRGWordFirst_dropLastShift hr hrrg
      refine ⟨(dropLastShift ω, u, b), Finset.mem_product.mpr ⟨mem_typeBRRGWordsFirst.mpr ⟨hd, by
        have h1 := negLabels_insertShift (isTypeBRRGWordFirst_iff.mp hd).1 u b
        rw [heq, hneg] at h1; exact h1.symm⟩, Finset.mem_product.mpr ⟨Finset.mem_univ u,
          Finset.mem_univ b⟩⟩, heq⟩
    · rintro ⟨ω₀, u, b⟩ hx; dsimp only
      rw [finv_insertShift (isTypeBRRGWordFirst_iff.mp
        (mem_typeBRRGWordsFirst.mp (Finset.mem_product.mp hx).1).1).1 u b]
  rw [hpart1, hpart2, add_assoc, hSb1, hSb2, qrStirlingFirstB_def, ← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun ω₀ hω₀ ↦ ?_
  simp_rw [pow_add q (finv ω₀), ← Finset.mul_sum]
  rw [← mul_one_add (q ^ finv ω₀),
    sum_rankAbove_finv_q q (isTypeBRRGWordFirst_iff.mp (mem_typeBRRGWordsFirst.mp hω₀).1).1,
    pow_mul_one_add_qInt]

/-- Proposition 4.14: triangular recurrence
$s_q^B(n + 1, k + 1, r) = s_q^B(n, k, r) + (1 + [2n]_q) \cdot s_q^B(n, k + 1, r)$ whenever
$r \le n$, over any semiring `A`. -/
theorem qrStirlingFirstB_succ_succ_of_le {A : Type*} [Semiring A] (q : A) {n k r : ℕ}
    (hr : r ≤ n) :
    qrStirlingFirstB q (n + 1) (k + 1) r =
      qrStirlingFirstB q n k r +
        (1 + QAnalogue.qInt q (2 * n)) * qrStirlingFirstB q n (k + 1) r := by
  rw [qrStirlingFirstB_succ_partition q hr (k + 1)]; congr 1
  rw [show (typeBRRGWordsFirst (n + 1) (k + 1) r).filter
      (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧ (ω (Fin.last n)).1 < 0) =
      (typeBRRGWordsFirst (n + 1) (k + 1) r).filter (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧
        ((-1 : ℤ) < 0 ↔ (ω (Fin.last n)).1 < 0)) from by ext ω; simp]
  exact sum_filter_last_snd_eq_one_rrg q hr (k + 1) k (-1) (Or.inl rfl) (by simp)

/-- Column-`r` recurrence $s_q^B(n + 1, r, r) = (1 + [2n]_q) \cdot s_q^B(n, r, r)$ for $r \le n$
over any semiring `A`. -/
theorem qrStirlingFirstB_succ_of_le {A : Type*} [Semiring A] (q : A) {n r : ℕ} (hr : r ≤ n) :
    qrStirlingFirstB q (n + 1) r r =
      (1 + QAnalogue.qInt q (2 * n)) * qrStirlingFirstB q n r r := by
  cases r with
  | zero =>
    rw [qrStirlingFirstB_succ_partition q hr 0, show (typeBRRGWordsFirst (n + 1) 0 0).filter
        (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧ (ω (Fin.last n)).1 < 0) = ∅ from
      Finset.filter_eq_empty_iff.mpr fun ω hω hcond ↦ by
        have hv := (isTypeBRRGWordFirst_iff.mp (mem_typeBRRGWordsFirst.mp hω).1).1
        have hn := (mem_typeBRRGWordsFirst.mp hω).2
        rw [hv.typeBRGWordFirstNegLabels_eq_card_filter, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff] at hn
        exact hn (Finset.mem_univ (Fin.last n)) ⟨hcond.2, hcond.1⟩, Finset.sum_empty, zero_add]
  | succ r =>
    rw [qrStirlingFirstB_succ_succ_of_le q hr, qrStirlingFirstB_eq_zero_of_lt q r.lt_succ_self,
      zero_add]

/-- Column-zero recurrence $s_q^B(n + 1, 0) = (1 + [2n]_q) \cdot s_q^B(n, 0)$ over any semiring
`A`. -/
theorem qStirlingFirstB_succ_zero_rec {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    qStirlingFirstB q (n + 1) 0 = (1 + QAnalogue.qInt q (2 * n)) * qStirlingFirstB q n 0 := by
  simpa only [qrStirlingFirstB_zero_right] using qrStirlingFirstB_succ_of_le q (Nat.zero_le n)

/-- Proposition 4.11: triangular recurrence
$s_q^B(n + 1, k + 1) = s_q^B(n, k) + (1 + [2n]_q) \cdot s_q^B(n, k + 1)$ over any semiring `A`. -/
theorem qStirlingFirstB_succ_succ {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    qStirlingFirstB q (n + 1) (k + 1) =
      qStirlingFirstB q n k + (1 + QAnalogue.qInt q (2 * n)) * qStirlingFirstB q n (k + 1) := by
  simpa only [qrStirlingFirstB_zero_right] using
    qrStirlingFirstB_succ_succ_of_le q (Nat.zero_le n) (k := k)

/-- Diagonal boundary evaluation $s_q^B(n, n) = 1$ over any semiring `A`. -/
theorem qStirlingFirstB_self {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    qStirlingFirstB q n n = 1 := by
  induction n with
  | zero => simp [qStirlingFirstB_zero]
  | succ n ih => rw [qStirlingFirstB_succ_succ, ih, qStirlingFirstB_eq_zero_of_lt q n.lt_succ_self,
      mul_zero, add_zero]

/-! ### Column-zero expansion (Proposition 4.11 boundary) -/

private lemma one_add_pow_eq_sum_powerset {A : Type*} [Semiring A] (q : A) {n : ℕ}
    (S : Finset (Fin n)) : (1 + q) ^ #S = ∑ T ∈ S.powerset, q ^ #T := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haP : ∀ T ∈ s.powerset, a ∉ T := fun T hT h ↦ ha (Finset.mem_powerset.mp hT h)
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun T h1 h2 ↦ by
        rcases Finset.mem_image.mp h2 with ⟨U, _, rfl⟩
        exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a U))
    rw [Finset.card_insert_of_notMem ha, pow_succ', ih, add_mul, one_mul, Finset.powerset_insert,
      Finset.sum_union hdisj, Finset.sum_image (fun T₁ h1 T₂ h2 heq ↦ by
        simpa [Finset.erase_insert (haP T₁ h1), Finset.erase_insert (haP T₂ h2)] using
          congrArg (Finset.erase · a) heq), Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun T hT ↦ by
      rw [Finset.card_insert_of_notMem (haP T hT), pow_succ']

private def stripSign {n : ℕ} (ω : Fin n → ℤ × ℤ) (t : Fin n) : ℕ × ℕ :=
  ((ω t).1.natAbs, (ω t).2.natAbs)
private def nonOpeners {n : ℕ} (τ : Fin n → ℕ × ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun t : Fin n ↦ (τ t).2 ≠ 1)
private def signFromSubset {n : ℕ} (τ : Fin n → ℕ × ℕ) (S : Finset (Fin n)) (t : Fin n) :
    ℤ × ℤ := ((τ t).1, if t ∈ S then -((τ t).2 : ℤ) else ((τ t).2 : ℤ))

private theorem invB_eq_invA_stripSign {n : ℕ} {ω : Fin n → ℤ × ℤ} (hω : IsTypeBRGWordFirst ω) :
    invB ω = invA (stripSign ω) := by
  rw [invB_def, invA_def]; apply congrArg Finset.card; ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hij ↦ by
    rw [absLexLT_iff_pairLexLT_of_natAbs_ne (fun h ↦
      hij.ne ((isTypeBRGWordFirst_iff.mp hω).2.1 h).symm)]; rfl

private theorem stripSign_mem_typeARGWordsFirst {n : ℕ} (hn : 1 ≤ n) {ω : Fin n → ℤ × ℤ}
    (hω : ω ∈ typeBRGWordsFirst n 0) :
    typeARGWordFirstMax (stripSign ω) ∈ Finset.Icc 1 n ∧
      stripSign ω ∈ typeARGWordsFirst n (typeARGWordFirstMax (stripSign ω)) := by
  have hraw := isTypeBRGWordFirst_iff.mp (mem_typeBRGWordsFirst.mp hω).1
  refine ⟨Finset.mem_Icc.mpr ⟨by
      have hle := Finset.le_sup (f := fun u : Fin n ↦ (stripSign ω u).1)
        (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      rw [← typeARGWordFirstMax_def] at hle
      rcases hraw.2.2.1 hn with h | h <;> (simp only [stripSign, h] at hle; omega),
      by rw [typeARGWordFirstMax_def]; exact Finset.sup_le fun u _ ↦ (hraw.1 u).2.1⟩,
    mem_typeARGWordsFirst.mpr ⟨isTypeARGWordFirst_iff.mpr ⟨fun t ↦ hraw.1 t, hraw.2.1,
      fun h0 ↦ by rcases hraw.2.2.1 h0 with h | h <;> simp [stripSign, h],
      fun t ht ↦ hraw.2.2.2.1 t ht,
      fun t ht heq ↦ by dsimp [stripSign]; rw [hraw.2.2.2.2.1 t ht heq]; rfl,
      fun t ht hle ↦ by
        have ht2 := (hraw.1 t).2.2.1
        rcases hraw.2.2.2.2.2 t ht hle with ⟨s, hs | hs⟩ <;> exact ⟨s, Prod.ext
          (by dsimp [stripSign]; rw [hs]) (by dsimp [stripSign]; rw [hs]; omega)⟩⟩, rfl⟩⟩

private theorem card_nonOpeners {n l : ℕ} {τ : Fin n → ℕ × ℕ}
    (hτ : τ ∈ typeARGWordsFirst n l) : #(nonOpeners τ) = n - l := by
  rcases exists_leader_strictMono_of_mem_typeARGWordsFirst hτ with ⟨lead, hmono, hlead⟩
  have hmax := (mem_typeARGWordsFirst.mp hτ).2; rw [typeARGWordFirstMax_def] at hmax
  have hraw := isTypeARGWordFirst_iff.mp (mem_typeARGWordsFirst.mp hτ).1
  have hcomp : Finset.univ.filter (fun t : Fin n ↦ (τ t).2 = 1) = Finset.univ.image lead := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ht2 ↦ ?_, by rintro ⟨c, rfl⟩; rw [(hlead c).1]⟩
    have hle : (τ t).1 ≤ l :=
      hmax ▸ Finset.le_sup (f := fun s : Fin n ↦ (τ s).1) (Finset.mem_univ t)
    have h1 := (hraw.1 t).1; let c : Fin l := ⟨(τ t).1 - 1, by omega⟩
    exact ⟨c, ((hlead c).2.1 t).mp (Prod.ext (by dsimp [c]; omega) ht2) |>.symm⟩
  have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun t : Fin n ↦ (τ t).2 = 1)
  rw [hcomp, Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin] at hadd
  change l + #(nonOpeners τ) = n at hadd; omega

private theorem signFromSubset_mem_typeBRGWordsFirst {n l : ℕ} {τ : Fin n → ℕ × ℕ}
    (hτ : τ ∈ typeARGWordsFirst n l) {S : Finset (Fin n)} (hS : S ∈ (nonOpeners τ).powerset) :
    signFromSubset τ S ∈ typeBRGWordsFirst n 0 ∧
      stripSign (signFromSubset τ S) = τ ∧ finv (signFromSubset τ S) = 2 * invA τ + #S := by
  have hraw := isTypeARGWordFirst_iff.mp (mem_typeARGWordsFirst.mp hτ).1
  have hnat1 : ∀ u, (signFromSubset τ S u).1.natAbs = (τ u).1 := fun _ ↦ rfl
  have hnat2 : ∀ u, (signFromSubset τ S u).2.natAbs = (τ u).2 := fun u ↦ by
    dsimp [signFromSubset]; split_ifs <;> simp
  have hrg : IsTypeBRGWordFirst (signFromSubset τ S) := isTypeBRGWordFirst_iff.mpr
    ⟨fun t ↦ by rw [hnat1, hnat2]; exact hraw.1 t,
      fun _ _ h ↦ hraw.2.1 (by simpa only [hnat1, hnat2] using h), fun h0 ↦ Or.inl (by
        have hz := hraw.2.2.1 h0
        have hnot : (⟨0, h0⟩ : Fin n) ∉ S := fun h ↦
          (Finset.mem_filter.mp (Finset.mem_powerset.mp hS h)).2 (congrArg Prod.snd hz)
        simp [signFromSubset, hz, ite_else hnot]),
      fun t ht ↦ by simp_rw [hnat1]; exact hraw.2.2.2.1 t ht, fun t ht heq ↦ by
        simp_rw [hnat1] at heq; have ht1 := hraw.2.2.2.2.1 t ht heq
        have hnot : t ∉ S := fun h ↦ (Finset.mem_filter.mp (Finset.mem_powerset.mp hS h)).2 ht1
        simp [signFromSubset, ht1, ite_else hnot],
      fun t ht hle ↦ by
        simp_rw [hnat1] at hle; rcases hraw.2.2.2.2.2 t ht hle with ⟨s, hs⟩
        have ht2 := (hraw.1 t).2.2.1; refine ⟨s, ?_⟩; rw [hnat2 t]; dsimp [signFromSubset]; rw [hs]
        split_ifs <;> [right; left] <;> exact Prod.ext rfl (by dsimp only; omega)⟩
  have hneg : typeBRGWordFirstNegLabels (signFromSubset τ S) = 0 := by
    rw [hrg.typeBRGWordFirstNegLabels_eq_card_filter, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro t _ h; dsimp [signFromSubset] at h; have := (hraw.1 t).1; omega
  have hstrip : stripSign (signFromSubset τ S) = τ := funext fun t ↦
    Prod.ext (by simp [stripSign, signFromSubset]) (by dsimp [stripSign]; rw [hnat2 t])
  have hnegStat : negStat (signFromSubset τ S) = #S := by
    rw [negStat_def]; congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have ht1 := (hraw.1 t).2.2.1; by_cases htS : t ∈ S <;> simp [signFromSubset, htS]; omega
  refine ⟨mem_typeBRGWordsFirst.mpr ⟨hrg, hneg⟩, hstrip, ?_⟩
  rw [finv_def, invB_eq_invA_stripSign hrg, hstrip, hnegStat]

/-- Proposition 4.11 column-zero expansion: for $n \ge 1$,
$s_q^B(n, 0) = \sum_{\ell = 1}^n s_{q^2}^A(n, \ell)\, (1 + q)^{n - \ell}$ over any semiring `A`.
-/
theorem qStirlingFirstB_zero_right_eq {A : Type*} [Semiring A] (q : A) {n : ℕ} (hn : 1 ≤ n) :
    qStirlingFirstB q n 0 =
      ∑ l ∈ Finset.Icc 1 n, qStirlingFirstA (q ^ 2) n l * (1 + q) ^ (n - l) := by
  have hbij : ∑ x ∈ ((Finset.Icc 1 n).sigma (fun l ↦ typeARGWordsFirst n l)).sigma
      (fun p ↦ (nonOpeners p.2).powerset), q ^ finv (signFromSubset x.1.2 x.2) =
      qStirlingFirstB q n 0 := by
    rw [qStirlingFirstB_def]
    refine Finset.sum_bij (fun x _ ↦ signFromSubset x.1.2 x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨⟨l, τ⟩, S⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hp, hS⟩; rcases Finset.mem_sigma.mp hp with ⟨_, hτ⟩
      exact (signFromSubset_mem_typeBRGWordsFirst hτ hS).1
    · rintro ⟨⟨l₁, τ₁⟩, S₁⟩ hx₁ ⟨⟨l₂, τ₂⟩, S₂⟩ hx₂ heq; dsimp only at heq
      rcases Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₁).1 with ⟨_, hτ₁⟩
      rcases Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₂).1 with ⟨_, hτ₂⟩
      have hS₁ := (Finset.mem_sigma.mp hx₁).2; have hS₂ := (Finset.mem_sigma.mp hx₂).2
      have hτeq : τ₁ = τ₂ := by
        have := congrArg stripSign heq
        rwa [(signFromSubset_mem_typeBRGWordsFirst hτ₁ hS₁).2.1,
          (signFromSubset_mem_typeBRGWordsFirst hτ₂ hS₂).2.1] at this
      have hleq : l₁ = l₂ := (mem_typeARGWordsFirst.mp hτ₁).2.symm.trans
        ((congrArg typeARGWordFirstMax hτeq).trans (mem_typeARGWordsFirst.mp hτ₂).2)
      subst hleq; subst hτeq
      have hSeq : S₁ = S₂ := by
        ext t
        have hlt : (signFromSubset τ₁ S₁ t).2 < 0 ↔ (signFromSubset τ₁ S₂ t).2 < 0 := by rw [heq]
        have ht1 := ((isTypeARGWordFirst_iff.mp (mem_typeARGWordsFirst.mp hτ₁).1).1 t).2.2.1
        dsimp only [signFromSubset] at hlt ht1
        by_cases h1 : t ∈ S₁ <;> by_cases h2 : t ∈ S₂ <;> simp [h1, h2] at hlt ⊢ <;> omega
      subst hSeq; rfl
    · intro ω hω; obtain ⟨hl, hτ⟩ := stripSign_mem_typeARGWordsFirst hn hω
      let τ := stripSign ω; let S := Finset.univ.filter (fun t : Fin n ↦ (ω t).2 < 0)
      have hv := (mem_typeBRGWordsFirst.mp hω).1
      have hS : S ∈ (nonOpeners τ).powerset := Finset.mem_powerset.mpr fun t ht ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h1 ↦ by
          have := ((hv.snd_natAbs_eq_one_iff t).mp h1).1
          have := (Finset.mem_filter.mp ht).2; omega⟩
      have hpos : ∀ t : Fin n, 0 < (ω t).1 := fun t ↦ by
        rcases hv.exists_opener_same_fst t with ⟨u, hu1, _⟩
        have hneg := (mem_typeBRGWordsFirst.mp hω).2
        rw [hv.typeBRGWordFirstNegLabels_eq_card_filter, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff] at hneg
        have hnot := hneg (Finset.mem_univ u); have := (hv.1 u).1; rw [← hu1]; omega
      refine ⟨⟨⟨typeARGWordFirstMax τ, τ⟩, S⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨hl, hτ⟩, hS⟩, funext fun t ↦ Prod.ext
          (by dsimp [signFromSubset, τ, stripSign]; have := hpos t; omega)
          (by dsimp [signFromSubset, τ, stripSign, S]; split_ifs with ht
              · have := (Finset.mem_filter.mp ht).2; omega
              · have : ¬ (ω t).2 < 0 := fun h ↦ ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                omega)⟩
  rw [← hbij, Finset.sum_sigma, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [qStirlingFirstA_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hterm : ∑ S ∈ (nonOpeners τ).powerset, q ^ finv (signFromSubset τ S) =
      ∑ S ∈ (nonOpeners τ).powerset, (q ^ 2) ^ invA τ * q ^ #S :=
    Finset.sum_congr rfl fun S hS ↦ by
      rw [(signFromSubset_mem_typeBRGWordsFirst hτ hS).2.2, pow_add, pow_mul]
  rw [hterm, ← Finset.mul_sum, ← one_add_pow_eq_sum_powerset, card_nonOpeners hτ]

/-! ### $q = 1$ bridge, Proposition 2.5, and rising-factorial introduction equation -/

/-- Boundary evaluation $s^B(0, k) = \delta_{0k}$. -/
theorem typeBStirlingFirst_zero (k : ℕ) : typeBStirlingFirst 0 k = if k = 0 then 1 else 0 := by
  have h := qStirlingFirstB_zero (1 : ℕ) k; rwa [qStirlingFirstB_one, Nat.cast_id] at h

/-- Boundary vanishing $s^B(0, k + 1) = 0$. -/
theorem typeBStirlingFirst_zero_succ (k : ℕ) : typeBStirlingFirst 0 (k + 1) = 0 := by
  rw [typeBStirlingFirst_zero]; simp

/-- Column-zero recurrence $s^B(n + 1, 0) = (2n + 1)\, s^B(n, 0)$. -/
theorem typeBStirlingFirst_succ_zero (n : ℕ) :
    typeBStirlingFirst (n + 1) 0 = (2 * n + 1) * typeBStirlingFirst n 0 := by
  have h := qStirlingFirstB_succ_zero_rec (1 : ℕ) n
  simp only [qStirlingFirstB_one, Nat.cast_id, QAnalogue.qInt_one_left] at h
  rwa [add_comm 1 (2 * n)] at h

/-- Column-zero odd double-factorial evaluation $s^B(n, 0) = \prod_{j < n} (2j + 1)$. -/
theorem typeBStirlingFirst_zero_right (n : ℕ) :
    typeBStirlingFirst n 0 = ∏ j ∈ Finset.range n, (2 * j + 1) := by
  induction n with
  | zero => simp [typeBStirlingFirst_zero_zero]
  | succ n ih => rw [typeBStirlingFirst_succ_zero, ih, Finset.prod_range_succ, mul_comm]

/-- Combinatorial recurrence $s^B(n + 1, k + 1) = s^B(n, k) + (2n + 1)\, s^B(n, k + 1)$. -/
theorem typeBStirlingFirst_succ_succ (n k : ℕ) :
    typeBStirlingFirst (n + 1) (k + 1) =
      typeBStirlingFirst n k + (2 * n + 1) * typeBStirlingFirst n (k + 1) := by
  have h := qStirlingFirstB_succ_succ (1 : ℕ) n k
  simp only [qStirlingFirstB_one, Nat.cast_id, QAnalogue.qInt_one_left] at h
  rwa [add_comm 1 (2 * n)] at h

/-- Proposition 2.5: for $1 \le k < n$,
$s^B(n, k) = s^B(n - 1, k - 1) + (2n - 1)\, s^B(n - 1, k)$. -/
theorem typeBStirlingFirst_rec {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    typeBStirlingFirst n k =
      typeBStirlingFirst (n - 1) (k - 1) + (2 * n - 1) * typeBStirlingFirst (n - 1) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, typeBStirlingFirst_succ_succ]

/-- Identification $s^B(n, k) = c_B(n, k)$ with `Nat.stirlingFirstB`. -/
theorem typeBStirlingFirst_eq_stirlingFirstB (n k : ℕ) :
    typeBStirlingFirst n k = Nat.stirlingFirstB n k := by
  induction n generalizing k with
  | zero => cases k with | zero => rw [typeBStirlingFirst_zero_zero, Nat.stirlingFirstB_zero_zero]
                         | succ k => rw [typeBStirlingFirst_zero_succ, Nat.stirlingFirstB_zero_succ]
  | succ n ih => cases k with
    | zero => rw [typeBStirlingFirst_succ_zero, Nat.stirlingFirstB_succ_zero, ih 0]
    | succ k => rw [typeBStirlingFirst_succ_succ, Nat.stirlingFirstB_succ_succ, ih k, ih (k + 1)]

/-- Rising-factorial introduction identity (`\label{generalized first kind def}`, Eq. (1)):
$[X]_n^B = \prod_{j=0}^{n-1} (X + (2j + 1)) = \sum_{k=0}^n s^B(n, k)\, X^k$ over any semiring
`S`. -/
theorem ascPochhammerB_eq_sum_typeBStirlingFirst (S : Type*) [Semiring S] (n : ℕ) :
    ascPochhammerB S n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (typeBStirlingFirst n k : S) * (Polynomial.X : S[X]) ^ k := by
  simp_rw [typeBStirlingFirst_eq_stirlingFirstB]; exact ascPochhammerB_eq_sum_C_stirlingFirstB S n

/-- Scalar evaluation of the rising-factorial introduction identity. -/
theorem ascPochhammerB_eval_eq_sum_typeBStirlingFirst (S : Type*) [Semiring S] (n : ℕ) (t : S) :
    (ascPochhammerB S n).eval t =
      ∑ k ∈ Finset.range (n + 1), (typeBStirlingFirst n k : S) * t ^ k := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval t) (ascPochhammerB_eq_sum_typeBStirlingFirst S n)

/-- Triangular recurrence for $r$-Stirling numbers $s^B(n + 1, k + 1, r) = s^B(n, k, r) +
(2n + 1)\, s^B(n, k + 1, r)$ when $r \le n$. -/
theorem typeBRStirlingFirst_succ_succ_of_le {n k r : ℕ} (hr : r ≤ n) :
    typeBRStirlingFirst (n + 1) (k + 1) r =
      typeBRStirlingFirst n k r + (2 * n + 1) * typeBRStirlingFirst n (k + 1) r := by
  have h := qrStirlingFirstB_succ_succ_of_le (1 : ℕ) hr (k := k)
  simp only [qrStirlingFirstB_one, Nat.cast_id, QAnalogue.qInt_one_left] at h
  rwa [add_comm 1 (2 * n)] at h

/-! ### Example 4.13 -/

private lemma finv_eq_card {n : ℕ} (ω : Fin n → ℤ × ℤ) :
    finv ω = 2 * #{p : Fin n × Fin n | p.1 < p.2 ∧
      (((ω p.2).1.natAbs < (ω p.1).1.natAbs ∨
        ((ω p.2).1.natAbs = (ω p.1).1.natAbs ∧ (ω p.2).2.natAbs ≤ (ω p.1).2.natAbs)) ∧
        ω p.2 ≠ ω p.1)} + #{t : Fin n | (ω t).2 < 0} := by
  simp only [finv_def, invB_def, negStat_def, absLexLT_iff, absLexLE_iff]

/-- Base RG-word $\omega = (1,1)(2,1)(-3,1)(2,3)(2,-2) \in R^B_{(i)}(5, 1)$ of Example 4.13. -/
def examFinvBaseWord : Fin 5 → ℤ × ℤ := ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2)]

/-- Definitional unfolding of `examFinvBaseWord`. -/
theorem examFinvBaseWord_def :
    examFinvBaseWord = ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2)] := by rfl

/-- The twelve inserted RG-words of length $6$ in Example 4.13. -/
def examFinvInsertions : Fin 12 → Fin 6 → ℤ × ℤ :=
  ![![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (1, 2)],
    ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (1, -2)],
    ![(1, 1), (2, 1), (-3, 1), (2, 4), (2, -3), (2, 2)],
    ![(1, 1), (2, 1), (-3, 1), (2, 4), (2, -3), (2, -2)],
    ![(1, 1), (2, 1), (-3, 1), (2, 4), (2, -2), (2, 3)],
    ![(1, 1), (2, 1), (-3, 1), (2, 4), (2, -2), (2, -3)],
    ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (2, 4)],
    ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (2, -4)],
    ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (-3, 2)],
    ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (-3, -2)],
    ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (-4, 1)],
    ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (4, 1)]]

/-- Definitional unfolding of `examFinvInsertions`. -/
theorem examFinvInsertions_def :
    examFinvInsertions =
      ![![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (1, 2)],
        ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (1, -2)],
        ![(1, 1), (2, 1), (-3, 1), (2, 4), (2, -3), (2, 2)],
        ![(1, 1), (2, 1), (-3, 1), (2, 4), (2, -3), (2, -2)],
        ![(1, 1), (2, 1), (-3, 1), (2, 4), (2, -2), (2, 3)],
        ![(1, 1), (2, 1), (-3, 1), (2, 4), (2, -2), (2, -3)],
        ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (2, 4)],
        ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (2, -4)],
        ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (-3, 2)],
        ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (-3, -2)],
        ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (-4, 1)],
        ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2), (4, 1)]] := by rfl

/-- Verification of Example 4.13: membership of the base word and
all twelve insertions in $R^B_{(i)}$, base $\mathrm{finv} = 7$, exact increments
$[8, 9, 6, 7, 4, 5, 2, 3, 0, 1, 0, 0]$, and non-split-preserving contribution $1 + [10]_q$. -/
theorem finv_examInsertions {A : Type*} [Semiring A] (q : A) :
    examFinvBaseWord ∈ typeBRGWordsFirst 5 1 ∧ finv examFinvBaseWord = 7 ∧
      (∀ i : Fin 12, examFinvInsertions i ∈ typeBRGWordsFirst 6 (if i = 10 then 2 else 1)) ∧
      (List.finRange 12).map
          (fun i ↦ finv (examFinvInsertions i) - finv examFinvBaseWord) =
        [8, 9, 6, 7, 4, 5, 2, 3, 0, 1, 0, 0] ∧
      (∑ i ∈ Finset.univ.erase (10 : Fin 12),
          q ^ (finv (examFinvInsertions i) - finv examFinvBaseWord)) =
        1 + QAnalogue.qInt q 10 := by
  have hmap : (List.finRange 12).map
      (fun i ↦ finv (examFinvInsertions i) - finv examFinvBaseWord) =
      [8, 9, 6, 7, 4, 5, 2, 3, 0, 1, 0, 0] := by
    simp_rw [finv_eq_card]; rw [examFinvInsertions_def, examFinvBaseWord_def]; decide
  refine ⟨by rw [mem_typeBRGWordsFirst, examFinvBaseWord_def]; decide,
    by rw [finv_eq_card, examFinvBaseWord_def]; decide,
    fun i ↦ by rw [mem_typeBRGWordsFirst, examFinvInsertions_def]; fin_cases i <;> decide,
    hmap, ?_⟩
  let d : Fin 12 → ℕ := ![8, 9, 6, 7, 4, 5, 2, 3, 0, 1, 0, 0]
  have hd : ∀ i : Fin 12, finv (examFinvInsertions i) - finv examFinvBaseWord = d i := fun i ↦ by
    have hget := congrArg (·[i.1]?) hmap; fin_cases i <;> simpa [d] using hget
  have herase : Finset.univ.erase (10 : Fin 12) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11} := by decide
  simp_rw [hd, herase]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, d]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, QAnalogue.qInt_succ,
    QAnalogue.qInt_zero, zero_add, pow_zero, pow_one]; abel

/-! ### Transition polynomials and corollaries (Section 4.2.4) -/

/-- Proposition 4.17: for $r \le n$,
$\prod_{j = r}^{n - 1} (X + 1 + [2j]_q) = \sum_{k = 0}^{n - r} s_q^B(n, r + k, r)\, X^k$ in
$A[X]$ over any commutative semiring `A`. -/
theorem prod_Ico_X_add_one_add_qInt_eq_sum_qrStirlingFirstB
    {A : Type*} [CommSemiring A] (q : A) {n r : ℕ} (hr : r ≤ n) :
    ∏ j ∈ Finset.Ico r n, (Polynomial.X + Polynomial.C (1 + QAnalogue.qInt q (2 * j))) =
      ∑ k ∈ Finset.range (n - r + 1),
        Polynomial.C (qrStirlingFirstB q n (r + k) r) * (Polynomial.X : A[X]) ^ k := by
  have hcoeff : ∀ m' d : ℕ, (∑ k ∈ Finset.range (m' + 1),
      Polynomial.C (qrStirlingFirstB q (r + m') (r + k) r) * (Polynomial.X : A[X]) ^ k).coeff d =
      qrStirlingFirstB q (r + m') (r + d) r := fun m' d ↦ by
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hd <;> [rfl; exact (qrStirlingFirstB_eq_zero_of_gt q (by omega)).symm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr; rw [Nat.add_sub_cancel_left]; clear hr
  induction m with
  | zero => simp [qrStirlingFirstB_self_self_self]
  | succ m ih =>
    rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (by omega : r ≤ r + m), ih]
    ext d; rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, Nat.add_assoc r m 1,
      hcoeff (m + 1) d, hcoeff m d]
    cases d with
    | zero => simp only [Polynomial.coeff_mul_X_zero, zero_add, add_zero]
              rw [mul_comm, ← qrStirlingFirstB_succ_of_le q (by omega : r ≤ r + m), Nat.add_assoc]
    | succ k => simp only [Polynomial.coeff_mul_X]
                rw [hcoeff m k, mul_comm _ (1 + _), show r + (k + 1) = (r + k) + 1 by omega,
                  ← qrStirlingFirstB_succ_succ_of_le q (by omega : r ≤ r + m), Nat.add_assoc]

/-- Shifted $q,r$-transition identity (Eq. (L1030)): for $r \le n$,
$X^r \prod_{j = r}^{n - 1} (X + 1 + [2j]_q) = \sum_{k = r}^n s_q^B(n, k, r)\, X^k$. -/
theorem X_pow_mul_prod_Ico_eq_sum_Icc_qrStirlingFirstB
    {A : Type*} [CommSemiring A] (q : A) {n r : ℕ} (hr : r ≤ n) :
    (Polynomial.X : A[X]) ^ r *
        ∏ j ∈ Finset.Ico r n, (Polynomial.X + Polynomial.C (1 + QAnalogue.qInt q (2 * j))) =
      ∑ k ∈ Finset.Icc r n,
        Polynomial.C (qrStirlingFirstB q n k r) * (Polynomial.X : A[X]) ^ k := by
  rw [prod_Ico_X_add_one_add_qInt_eq_sum_qrStirlingFirstB q hr, Finset.mul_sum]
  rw [show Finset.Icc r n = (Finset.range (n - r + 1)).map ⟨(r + ·), add_right_injective r⟩ from
    by ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
       exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - r, by omega, by omega⟩, by rintro ⟨a, ha, rfl⟩; omega⟩,
    Finset.sum_map]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Function.Embedding.coeFn_mk]; ring

/-- Proposition 4.15:
$\prod_{j = 0}^{n - 1} (X + 1 + [2j]_q) = \sum_{k = 0}^n s_q^B(n, k)\, X^k$ in $A[X]$ over any
commutative semiring `A`. -/
theorem prod_X_add_one_add_qInt_eq_sum_qStirlingFirstB
    {A : Type*} [CommSemiring A] (q : A) (n : ℕ) :
    ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (1 + QAnalogue.qInt q (2 * j))) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (qStirlingFirstB q n k) * (Polynomial.X : A[X]) ^ k := by
  simpa [Nat.Ico_zero_eq_range, qrStirlingFirstB_zero_right] using
    prod_Ico_X_add_one_add_qInt_eq_sum_qrStirlingFirstB q (Nat.zero_le n)

/-- Scalar evaluation of Proposition 4.15:
$\prod_{j = 0}^{n - 1} (t + 1 + [2j]_q) = \sum_{k = 0}^n s_q^B(n, k)\, t^k$. -/
theorem prod_add_one_add_qInt_eq_sum_qStirlingFirstB
    {A : Type*} [CommSemiring A] (q t : A) (n : ℕ) :
    ∏ j ∈ Finset.range n, (t + (1 + QAnalogue.qInt q (2 * j))) =
      ∑ k ∈ Finset.range (n + 1), qStirlingFirstB q n k * t ^ k := by
  have h := congrArg (Polynomial.eval t) (prod_X_add_one_add_qInt_eq_sum_qStirlingFirstB q n)
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using h

/-- Corollary (L1013): for $n \ge 1$,
$\prod_{j = 0}^{n - 1} (1 + [2j]_q) = \sum_{\ell = 1}^n s_{q^2}^A(n, \ell)\, (1 + q)^{n - \ell}$. -/
theorem prod_one_add_qInt_eq_sum_qStirlingFirstA
    {A : Type*} [CommSemiring A] (q : A) {n : ℕ} (hn : 1 ≤ n) :
    ∏ j ∈ Finset.range n, (1 + QAnalogue.qInt q (2 * j)) =
      ∑ l ∈ Finset.Icc 1 n, qStirlingFirstA (q ^ 2) n l * (1 + q) ^ (n - l) := by
  have h := prod_add_one_add_qInt_eq_sum_qStirlingFirstB q 0 n; simp only [zero_add] at h
  rw [Finset.sum_range_succ', pow_zero, mul_one,
    Finset.sum_eq_zero (fun k _ ↦ by simp [pow_succ]), zero_add] at h
  exact h.trans (qStirlingFirstB_zero_right_eq q hn)

/-- Coefficient extraction from Proposition 4.15: the coefficient of $X^k$ in
$\prod_{j < n} (X + 1 + [2j]_q)$ equals $s_q^B(n, k)$. -/
theorem coeff_prod_X_add_one_add_qInt {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    (∏ j ∈ Finset.range n,
      (Polynomial.X + Polynomial.C (1 + QAnalogue.qInt q (2 * j)))).coeff k =
      qStirlingFirstB q n k := by
  rw [prod_X_add_one_add_qInt_eq_sum_qStirlingFirstB, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs <;> [rfl; exact (qStirlingFirstB_eq_zero_of_lt q (by omega)).symm]

/-- Small evaluation check at $n = 2$: $s_q^B(2, 0) = 2 + q$ and $s_q^B(2, 1) = 3 + q$, together
with the step-$3$ sum $1 + q^2 + q^3 + 1 + q = 1 + [4]_q$ of Example 4.16. -/
theorem qStirlingFirstB_two_eval {A : Type*} [CommSemiring A] (q : A) :
    qStirlingFirstB q 2 0 = 2 + q ∧
      qStirlingFirstB q 2 1 = 3 + q ∧
      (1 : A) + q ^ 2 + q ^ 3 + 1 + q = 1 + QAnalogue.qInt q 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [qStirlingFirstB_succ_zero_rec, qStirlingFirstB_succ_zero_rec, qStirlingFirstB_zero,
      ite_then rfl, mul_one, QAnalogue.qInt_zero, add_zero, mul_one,
      QAnalogue.qInt_succ, QAnalogue.qInt_one_right]; ring
  · rw [qStirlingFirstB_succ_succ, qStirlingFirstB_succ_zero_rec, qStirlingFirstB_zero,
      ite_then rfl, qStirlingFirstB_self, QAnalogue.qInt_zero, add_zero, mul_one, mul_one,
      QAnalogue.qInt_succ, QAnalogue.qInt_one_right]; ring
  · simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero, zero_add, pow_zero, pow_one]; abel

end Papers.arxiv_2401_08365
