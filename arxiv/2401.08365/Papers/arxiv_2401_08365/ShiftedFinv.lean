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
public import PaperLib.Combinatorics.TypeBStirling.Basic
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import Mathlib.Tactic.Abel

/-!
# Shifted Flag-Inversion Statistic and Shifted $q$-Stirling Numbers of Type $B$

Formalizes $\mathrm{nl}$, $\mathrm{sfinv} = \mathrm{finv} + \mathrm{nl}$, Example 5.2(a)–(b),
$ss_q^B(n, k)$, Proposition 5.3 (triangular recurrence and boundaries), Proposition 5.5
(transition polynomial), and the $q = 1$ bridge to `typeBStirlingFirst` and `Nat.stirlingFirstB`,
under standard Lean axioms for Eli Bagno and David Garber, *Combinatorics of $q,r$-analogues of
Stirling numbers of type $B$* (`arXiv:2401.08365`).

## Source correspondence

- `main.tex`, lines 1064–1147 (Section 5.1, Definitions
  `\label{def sfinv}`, Example
  `\label{example sfinv}`, and Propositions `\label{recursion q shifted stirling B}`–
  `\label{generating function of q analogue for the variation}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08365

open scoped Finset Polynomial

/-! ### The $\mathrm{nl}$ and $\mathrm{sfinv}$ statistics -/

/-- Non-leading coordinate count $\mathrm{nl}(\omega) = \#\{t \mid j_t \neq 1\}$. -/
def nl {n : ℕ} (ω : Fin n → ℤ × ℤ) : ℕ := #{t : Fin n | (ω t).2 ≠ 1}

/-- Definitional unfolding of `nl`. -/
theorem nl_def {n : ℕ} (ω : Fin n → ℤ × ℤ) : nl ω = #{t : Fin n | (ω t).2 ≠ 1} := by rfl

/-- Shifted flag-inversion $\mathrm{sfinv}(\omega) = \mathrm{finv}(\omega) + \mathrm{nl}(\omega)$.
-/
def sfinv {n : ℕ} (ω : Fin n → ℤ × ℤ) : ℕ := finv ω + nl ω

/-- Definitional unfolding of `sfinv`. -/
theorem sfinv_def {n : ℕ} (ω : Fin n → ℤ × ℤ) : sfinv ω = finv ω + nl ω := by rfl

/-- Explicit expansion $\mathrm{sfinv}(\omega) = 2\,\mathrm{inv}_B(\omega) + \mathrm{neg}(\omega)
+ \mathrm{nl}(\omega)$. -/
theorem sfinv_eq_two_mul_invB_add {n : ℕ} (ω : Fin n → ℤ × ℤ) :
    sfinv ω = 2 * invB ω + negStat ω + nl ω := by rw [sfinv_def, finv_def]

/-- For any $\pi \in B_n$, $\mathrm{nl}(\Phi^B(\pi)) = n - \mathrm{repCycleCount}(\pi)$. -/
theorem nl_phiB_eq_sub_repCycleCount {n : ℕ} (π : SignedPerm n) :
    nl (phiB π) = n - repCycleCount π := by
  rw [nl_def, repCycleCount_def, ← card_filter_isCycleMin π.perm]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun t : Fin n ↦ (phiB π t).2 = 1)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hcard : #{t : Fin n | (phiB π t).2 = 1} = #{i : Fin n | IsCycleMin π.perm i} := by
    congr 1; ext t; simp [phiB_snd_eq_one_iff]
  change #{t : Fin n | ¬ (phiB π t).2 = 1} = _; rw [← hcard]; omega

/-- Example 5.2(a): for `examRG1NonSplitPerm`, $\mathrm{nl}(\Phi^B(\pi)) = 5$ and
$\mathrm{sfinv}(\Phi^B(\pi)) = 32$. -/
theorem sfinv_examRG1NonSplitPerm :
    nl (phiB examRG1NonSplitPerm) = 5 ∧ sfinv (phiB examRG1NonSplitPerm) = 32 := by
  have hnl : nl (phiB examRG1NonSplitPerm) = 5 := by rw [nl_def, phiB_examRG1NonSplitPerm]; decide
  exact ⟨hnl, by rw [sfinv_def, stats_examRG1NonSplitPerm.2.2.1, hnl]⟩

/-- Base word $[(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2)]$ from Example 5.2(b). -/
def examSfinvBaseWord : Fin 5 → ℤ × ℤ := ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2)]

/-- Definitional unfolding of `examSfinvBaseWord`. -/
theorem examSfinvBaseWord_def :
    examSfinvBaseWord = ![(1, 1), (2, 1), (-3, 1), (2, 3), (2, -2)] := by rfl

/-- Twelve explicit length-$6$ insertions of $6$ into `examSfinvBaseWord` from Example 5.2(b). -/
def examSfinvInsertions : List (Fin 6 → ℤ × ℤ) :=
  [ ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(1,2)], ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(1,-2)],
    ![(1,1),(2,1),(-3,1),(2,4),(2,-3),(2,2)], ![(1,1),(2,1),(-3,1),(2,4),(2,-3),(2,-2)],
    ![(1,1),(2,1),(-3,1),(2,4),(2,-2),(2,3)], ![(1,1),(2,1),(-3,1),(2,4),(2,-2),(2,-3)],
    ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(2,4)], ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(2,-4)],
    ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(-3,2)], ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(-3,-2)],
    ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(-4,1)], ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(4,1)] ]

/-- Definitional unfolding of `examSfinvInsertions`. -/
theorem examSfinvInsertions_def : examSfinvInsertions =
  [ ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(1,2)], ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(1,-2)],
    ![(1,1),(2,1),(-3,1),(2,4),(2,-3),(2,2)], ![(1,1),(2,1),(-3,1),(2,4),(2,-3),(2,-2)],
    ![(1,1),(2,1),(-3,1),(2,4),(2,-2),(2,3)], ![(1,1),(2,1),(-3,1),(2,4),(2,-2),(2,-3)],
    ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(2,4)], ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(2,-4)],
    ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(-3,2)], ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(-3,-2)],
    ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(-4,1)], ![(1,1),(2,1),(-3,1),(2,3),(2,-2),(4,1)] ] :=
  by rfl

private theorem sfinv_eq_eval {n : ℕ} (ω : Fin n → ℤ × ℤ) :
    sfinv ω = 2 * #{p : Fin n × Fin n | p.1 < p.2 ∧ (((ω p.2).1.natAbs < (ω p.1).1.natAbs ∨
        ((ω p.2).1.natAbs = (ω p.1).1.natAbs ∧ (ω p.2).2.natAbs ≤ (ω p.1).2.natAbs)) ∧
        ω p.2 ≠ ω p.1)} + #{t : Fin n | (ω t).2 < 0} + #{t : Fin n | (ω t).2 ≠ 1} := by
  simp only [sfinv_def, finv_def, invB_def, negStat_def, nl_def, absLexLT_iff, absLexLE_iff]

/-- Example 5.2(b): every word in `examSfinvInsertions` is a valid type $B$ RG-word of the first
kind, the ten non-leading insertions increase `nl` by $1$ with `sfinv` shifts
`[9, 10, 7, 8, 5, 6, 3, 4, 1, 2]` while the two $(\pm 4, 1)$ insertions have shift $0$, and
the $12$-term generating sum equals $1 + [11]_q$. -/
theorem sfinv_examInsertions :
    (IsTypeBRGWordFirst examSfinvBaseWord ∧ ∀ ω' ∈ examSfinvInsertions, IsTypeBRGWordFirst ω') ∧
    (nl examSfinvBaseWord = 2 ∧ sfinv examSfinvBaseWord = 9) ∧
    (examSfinvInsertions.map (fun ω' ↦ nl ω') = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2]) ∧
    (examSfinvInsertions.map (fun ω' ↦ sfinv ω' - sfinv examSfinvBaseWord) =
      [9, 10, 7, 8, 5, 6, 3, 4, 1, 2, 0, 0]) ∧
    (∀ {A : Type*} [Semiring A] (q : A),
      (examSfinvInsertions.map (fun ω' ↦ q ^ (sfinv ω' - sfinv examSfinvBaseWord))).sum =
        1 + QAnalogue.qInt q 11) := by
  have hsb : sfinv examSfinvBaseWord = 9 := by rw [sfinv_eq_eval, examSfinvBaseWord_def]; decide
  have hsh : examSfinvInsertions.map (fun ω' ↦ sfinv ω' - sfinv examSfinvBaseWord) =
      [9, 10, 7, 8, 5, 6, 3, 4, 1, 2, 0, 0] := by
    rw [hsb, examSfinvInsertions_def]; simp only [List.map_cons, List.map_nil, sfinv_eq_eval]
    decide
  refine ⟨⟨by rw [examSfinvBaseWord_def, isTypeBRGWordFirst_iff, Function.Injective]; decide,
    fun ω' hω' ↦ by
      rw [examSfinvInsertions_def] at hω'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hω'
      rcases hω' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [isTypeBRGWordFirst_iff, Function.Injective]; decide)⟩,
    ⟨by rw [nl_def, examSfinvBaseWord_def]; decide, hsb⟩,
    by rw [examSfinvInsertions_def]; simp only [List.map_cons, List.map_nil, nl_def]; decide,
    hsh, fun q ↦ ?_⟩
  rw [show examSfinvInsertions.map (fun ω' ↦ q ^ (sfinv ω' - sfinv examSfinvBaseWord)) =
      ([9, 10, 7, 8, 5, 6, 3, 4, 1, 2, 0, 0] : List ℕ).map (fun r ↦ q ^ r) from by
    rw [← hsh, List.map_map]; rfl, QAnalogue.qInt_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, pow_zero, pow_one, add_zero, zero_add]; abel

/-! ### The $q$-shifted-Stirling numbers $ss_q^B(n, k)$ -/

/-- The $q$-shifted-Stirling number $ss_q^B(n, k) = \sum_{\omega \in R^B_{(i)}(n, k)}
q^{\mathrm{sfinv}(\omega)}$ of type $B$ of the first kind over any semiring `A`. -/
def qShiftedStirlingFirstB {A : Type*} [Semiring A] (q : A) (n k : ℕ) : A :=
  ∑ ω ∈ typeBRGWordsFirst n k, q ^ sfinv ω
/-- Definitional unfolding of `qShiftedStirlingFirstB`. -/
theorem qShiftedStirlingFirstB_def {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    qShiftedStirlingFirstB q n k = ∑ ω ∈ typeBRGWordsFirst n k, q ^ sfinv ω := by rfl
private theorem isTypeBRGWordFirst_empty (ω : Fin 0 → ℤ × ℤ) : IsTypeBRGWordFirst ω :=
  isTypeBRGWordFirst_iff.mpr ⟨fun t ↦ t.elim0, fun s _ _ ↦ Subsingleton.elim s _,
    fun h ↦ absurd h (by omega), fun t ↦ t.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0⟩
private theorem negLabels_empty (ω : Fin 0 → ℤ × ℤ) : typeBRGWordFirstNegLabels ω = 0 := by
  rw [(isTypeBRGWordFirst_empty ω).typeBRGWordFirstNegLabels_eq_card_filter, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]; exact fun t _ ↦ t.elim0
/-- Boundary evaluation $ss_q^B(0, k) = \delta_{0, k}$ over any semiring `A`. -/
theorem qShiftedStirlingFirstB_zero {A : Type*} [Semiring A] (q : A) (k : ℕ) :
    qShiftedStirlingFirstB q 0 k = if k = 0 then 1 else 0 := by
  rw [qShiftedStirlingFirstB_def]; by_cases hk : k = 0
  · subst hk; rw [show typeBRGWordsFirst 0 0 = {Fin.elim0} from by
        ext ω; simp only [mem_typeBRGWordsFirst, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨isTypeBRGWordFirst_empty ω,
          negLabels_empty ω⟩⟩, Finset.sum_singleton, show sfinv (Fin.elim0 : Fin 0 → ℤ × ℤ) = 0
        from by rw [sfinv_eq_eval]; decide, pow_zero, ite_eq_left rfl]
  · rw [show typeBRGWordsFirst 0 k = ∅ from by
        ext ω; simp only [mem_typeBRGWordsFirst, Finset.notMem_empty, iff_false, not_and]
        exact fun _ hneg ↦ hk (by rw [negLabels_empty] at hneg; exact hneg.symm),
      Finset.sum_empty, ite_eq_right hk]
/-- Upper-triangular vanishing: $ss_q^B(n, k) = 0$ whenever $n < k$. -/
theorem qShiftedStirlingFirstB_eq_zero_of_lt {A : Type*} [Semiring A] (q : A)
    {n k : ℕ} (h : n < k) : qShiftedStirlingFirstB q n k = 0 := by
  rw [qShiftedStirlingFirstB_def, show typeBRGWordsFirst n k = ∅ from by
      ext ω; simp only [mem_typeBRGWordsFirst, Finset.notMem_empty, iff_false, not_and]
      intro hω hneg; rw [hω.typeBRGWordFirstNegLabels_eq_card_filter] at hneg
      have := (Finset.univ.filter (fun t : Fin n ↦ (ω t).1 < 0 ∧ (ω t).2 = 1)).card_le_univ
      rw [Fintype.card_fin] at this
      exact absurd hneg (by change #{t : Fin n | (ω t).1 < 0 ∧ (ω t).2 = 1} ≠ k; omega),
    Finset.sum_empty]

/-! ### Deletion/insertion maps and recursion proof for $ss_q^B(n, k)$ -/

private theorem fst_natAbs_le_idx_add_one {n : ℕ} {ω : Fin n → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) (t : Fin n) : (ω t).1.natAbs ≤ t.val + 1 := by
  have hraw := isTypeBRGWordFirst_iff.mp hω
  suffices ∀ m : ℕ, ∀ s : Fin n, s.val = m → (ω s).1.natAbs ≤ m + 1 from this t.val t rfl
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro s hs; rcases Nat.eq_zero_or_pos s.val with hs0 | hspos
    · have h0 : 0 < n := Nat.zero_lt_of_lt s.isLt; have hs' : s = ⟨0, h0⟩ := Fin.ext hs0
      have : (ω s).1.natAbs = 1 := by
        rcases hraw.2.2.1 h0 with h | h <;> (rw [← hs'] at h; simp [h])
      omega
    · have : (Finset.univ.filter (· < s)).sup (fun v ↦ (ω v).1.natAbs) ≤ s.val :=
        Finset.sup_le fun v hv ↦ by
          have hlt : v.val < s.val := Fin.lt_def.mp (Finset.mem_filter.mp hv).2
          have := ih v.val (hs ▸ hlt) v rfl; omega
      have := hraw.2.2.2.1 s hspos; omega

private theorem exists_snd_natAbs {n : ℕ} {ω : Fin n → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) (t : Fin n) {d : ℕ} (hd : d < (ω t).2.natAbs) :
    ∃ s : Fin n, (ω s).1 = (ω t).1 ∧ (ω s).2.natAbs = (ω t).2.natAbs - d := by
  have hraw := isTypeBRGWordFirst_iff.mp hω
  have hpred {u : Fin n} (hb : 1 < (ω u).2.natAbs) :
      ∃ s : Fin n, (ω s).1 = (ω u).1 ∧ (ω s).2.natAbs = (ω u).2.natAbs - 1 := by
    have h0 : 0 < n := Nat.zero_lt_of_lt u.isLt; have hupos : 0 < u.val := by
      by_contra h0v; have hu : u = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0v)
      have : (ω u).2.natAbs = 1 := by
        rcases hraw.2.2.1 h0 with h | h <;> (rw [← hu] at h; simp [h])
      omega
    have hle : (ω u).1.natAbs ≤ (Finset.univ.filter (· < u)).sup (fun s ↦ (ω s).1.natAbs) := by
      have := hraw.2.2.2.1 u hupos; have := fun heq ↦ hraw.2.2.2.2.1 u hupos heq; omega
    rcases hraw.2.2.2.2.2 u hupos hle with ⟨s, hs | hs⟩ <;>
      exact ⟨s, by simp [hs], by rw [hs]; omega⟩
  induction d with
  | zero => exact ⟨t, rfl, rfl⟩
  | succ d ih =>
    rcases ih (by omega) with ⟨v, hv1, hv2⟩
    rcases hpred (u := v) (by omega) with ⟨s, hs1, hs2⟩; exact ⟨s, hs1.trans hv1, by omega⟩

private theorem fst_eq_of_natAbs_eq {n : ℕ} {ω : Fin n → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) {s t : Fin n} (h : (ω s).1.natAbs = (ω t).1.natAbs) :
    (ω s).1 = (ω t).1 := by
  have hraw := isTypeBRGWordFirst_iff.mp hω
  rcases exists_snd_natAbs hω s (d := (ω s).2.natAbs - 1) (by have := (hraw.1 s).2.2.1; omega)
    with ⟨s₀, hs1, hs2⟩
  rcases exists_snd_natAbs hω t (d := (ω t).2.natAbs - 1) (by have := (hraw.1 t).2.2.1; omega)
    with ⟨t₀, ht1, ht2⟩
  exact hs1 ▸ ht1 ▸ congrArg (fun k ↦ (ω k).1) (hraw.2.1 (Prod.ext (by dsimp; rw [hs1, ht1, h])
    (by dsimp; have := (hraw.1 s).2.2.1; have := (hraw.1 t).2.2.1; omega)))

private theorem snd_natAbs_le_of_last_ne {n : ℕ} {ω : Fin (n + 1) → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) {s : Fin n}
    (hne : (ω s.castSucc).1.natAbs ≠ (ω (Fin.last n)).1.natAbs) :
    (ω s.castSucc).2.natAbs ≤ n := by
  have hsub : Finset.Icc 1 (ω s.castSucc).2.natAbs ⊆
      Finset.univ.image (fun w : Fin n ↦ (ω w.castSucc).2.natAbs) := fun m hm ↦ by
    rcases exists_snd_natAbs hω s.castSucc (d := (ω s.castSucc).2.natAbs - m)
      (by rcases Finset.mem_Icc.mp hm with ⟨_, h2⟩; omega) with ⟨u, hu1, hu2⟩
    obtain ⟨w, rfl⟩ := Fin.exists_castSucc_eq (i := u).mpr fun heq ↦
      hne (by rw [← congrArg Int.natAbs hu1, heq])
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w,
      by rcases Finset.mem_Icc.mp hm with ⟨_, _⟩; omega⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Nat.card_Icc, Finset.card_univ, Fintype.card_fin] at hle; omega

private def absExpand (y : ℤ) : ℤ := if 0 ≤ y then y + 1 else y - 1
private def absShrink (y : ℤ) : ℤ := if 0 ≤ y then y - 1 else y + 1
private theorem eq_pred_of_abs {m : ℕ} (ω : Fin m → ℤ × ℤ) (t s : Fin m)
    (h1 : (ω t).1 = (ω s).1) (h2 : (ω t).2.natAbs = (ω s).2.natAbs - 1)
    (hs : 1 ≤ (ω s).2.natAbs) : ω t = ((ω s).1, ((ω s).2.natAbs : ℤ) - 1) ∨
      ω t = ((ω s).1, -(((ω s).2.natAbs : ℤ) - 1)) := by
  rcases Int.natAbs_eq (ω t).2 with hp | hp <;> [left; right] <;> exact Prod.ext h1 (by omega)
private def dropLastShift {n : ℕ} (ω : Fin (n + 1) → ℤ × ℤ) (s : Fin n) : ℤ × ℤ :=
  if (ω s.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs ∧
      (ω (Fin.last n)).2.natAbs < (ω s.castSucc).2.natAbs then
    ((ω s.castSucc).1, absShrink (ω s.castSucc).2) else ω s.castSucc
private def insertNewMax {n : ℕ} (sgn : ℤ) (ω₀ : Fin n → ℤ × ℤ) : Fin (n + 1) → ℤ × ℤ :=
  Fin.snoc ω₀ (sgn * ((Finset.univ.sup (fun s : Fin n ↦ (ω₀ s).1.natAbs) + 1 : ℕ) : ℤ), 1)
private def insertShift {n : ℕ} (ω₀ : Fin n → ℤ × ℤ) (u : Fin n) (b : Bool) :
    Fin (n + 1) → ℤ × ℤ :=
  Fin.snoc (fun s : Fin n ↦ if (ω₀ s).1.natAbs = (ω₀ u).1.natAbs ∧
      (ω₀ u).2.natAbs < (ω₀ s).2.natAbs then ((ω₀ s).1, absExpand (ω₀ s).2) else ω₀ s)
    ((ω₀ u).1, if b then -(((ω₀ u).2.natAbs + 1 : ℕ) : ℤ) else (((ω₀ u).2.natAbs + 1 : ℕ) : ℤ))
private theorem dropLastShift_fst {n : ℕ} (ω : Fin (n + 1) → ℤ × ℤ) (s : Fin n) :
    (dropLastShift ω s).1 = (ω s.castSucc).1 := by dsimp [dropLastShift]; split_ifs <;> rfl
private theorem dropLastShift_snd_natAbs {n : ℕ} {ω : Fin (n + 1) → ℤ × ℤ}
    (ha : 1 ≤ (ω (Fin.last n)).2.natAbs) (s : Fin n) : (dropLastShift ω s).2.natAbs =
      if (ω s.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs ∧
          (ω (Fin.last n)).2.natAbs < (ω s.castSucc).2.natAbs then
        (ω s.castSucc).2.natAbs - 1 else (ω s.castSucc).2.natAbs := by
  dsimp [dropLastShift, absShrink]; split_ifs <;> omega
private theorem insertShift_fst {n : ℕ} (ω₀ : Fin n → ℤ × ℤ) (u : Fin n) (b : Bool) (s : Fin n) :
    (insertShift ω₀ u b s.castSucc).1 = (ω₀ s).1 := by
  simp only [insertShift, Fin.snoc_castSucc]; split_ifs <;> rfl
private theorem insertShift_snd_natAbs {n : ℕ} (ω₀ : Fin n → ℤ × ℤ) (u : Fin n) (b : Bool)
    (s : Fin n) : (insertShift ω₀ u b s.castSucc).2.natAbs =
      if (ω₀ s).1.natAbs = (ω₀ u).1.natAbs ∧ (ω₀ u).2.natAbs < (ω₀ s).2.natAbs then
        (ω₀ s).2.natAbs + 1 else (ω₀ s).2.natAbs := by
  simp only [insertShift, Fin.snoc_castSucc, absExpand]; split_ifs <;> omega
private theorem insertShift_last_snd_natAbs {n : ℕ} (ω₀ : Fin n → ℤ × ℤ) (u : Fin n) (b : Bool) :
    (insertShift ω₀ u b (Fin.last n)).2.natAbs = (ω₀ u).2.natAbs + 1 := by
  simp only [insertShift, Fin.snoc_last]; cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
private theorem sup_filter_lt_castSucc_congr {n : ℕ} {f : Fin (n + 1) → ℕ} {g : Fin n → ℕ}
    (h : ∀ s : Fin n, f s.castSucc = g s) (s : Fin n) :
    (Finset.univ.filter (· < s.castSucc)).sup f = (Finset.univ.filter (· < s)).sup g := by
  rw [show Finset.univ.filter (· < s.castSucc) = (Finset.univ.filter (· < s)).image Fin.castSucc
      from by ext t; induction t using Fin.lastCases <;>
        simp [Fin.not_lt.mpr (Fin.le_last _), Fin.castSucc_lt_castSucc_iff], Finset.sup_image]
  exact Finset.sup_congr rfl fun v _ ↦ h v
private theorem sup_filter_lt_last_congr {n : ℕ} {f : Fin (n + 1) → ℕ} {g : Fin n → ℕ}
    (h : ∀ s : Fin n, f s.castSucc = g s) :
    (Finset.univ.filter (· < Fin.last n)).sup f = Finset.univ.sup g := by
  rw [show Finset.univ.filter (· < Fin.last n) = Finset.univ.image Fin.castSucc from by
      ext t; induction t using Fin.lastCases <;> simp [Fin.castSucc_lt_last], Finset.sup_image]
  exact Finset.sup_congr rfl fun v _ ↦ h v
private theorem card_filter_fin_succ {n : ℕ} (P : Fin (n + 1) → Prop) [DecidablePred P] :
    #{t : Fin (n + 1) | P t} = #{s : Fin n | P s.castSucc} + (if P (Fin.last n) then 1 else 0) :=
  by rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
private theorem card_filter_lt_fin_succ {n : ℕ} (R : Fin (n + 1) → Fin (n + 1) → Prop)
    [DecidableRel R] : #{p : Fin (n + 1) × Fin (n + 1) | p.1 < p.2 ∧ R p.1 p.2} =
      #{p : Fin n × Fin n | p.1 < p.2 ∧ R p.1.castSucc p.2.castSucc} +
        #{s : Fin n | R s.castSucc (Fin.last n)} := by
  classical
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun j _ ↦
      ite_eq_right (fun h ↦ Fin.not_lt.mpr (Fin.le_last j) h.1)),
    add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Fin.sum_univ_castSucc]
  exact congr_arg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ ↦ if_congr (by simp [Fin.castSucc_lt_castSucc_iff]) rfl rfl)
    (if_congr (by simp [Fin.castSucc_lt_last]) rfl rfl)

private theorem isTypeBRGWordFirst_dropLastShift {n : ℕ} {ω : Fin (n + 1) → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) : IsTypeBRGWordFirst (dropLastShift ω) := by
  have hraw := isTypeBRGWordFirst_iff.mp hω; have ha2_pos := (hraw.1 (Fin.last n)).2.2.1
  have hlast_gt1 (s : Fin n) (hs : (ω s.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs) :
      1 < (ω (Fin.last n)).2.natAbs := by
    by_contra hle1; have hmax := ((hω.snd_natAbs_eq_one_iff (Fin.last n)).mp (by omega)).2
    have := Finset.le_sup (s := Finset.univ.filter (· < Fin.last n)) (f := fun t ↦ (ω t).1.natAbs)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last s⟩); omega
  have hfst := dropLastShift_fst ω; have hsnd := dropLastShift_snd_natAbs ha2_pos
  have hsup (s : Fin n) := (sup_filter_lt_castSucc_congr (f := fun v ↦ (ω v).1.natAbs)
    (g := fun v ↦ (dropLastShift ω v).1.natAbs) (fun v ↦ congrArg Int.natAbs (hfst v).symm)
    s).symm
  have hne_last (v : Fin n) (h1 : (ω v.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs) :
      (ω v.castSucc).2.natAbs ≠ (ω (Fin.last n)).2.natAbs :=
    fun h2 ↦ (Fin.castSucc_lt_last v).ne (hraw.2.1 (Prod.ext h1 h2))
  rw [isTypeBRGWordFirst_iff]; refine ⟨fun s ↦ ?_, fun s t heq ↦ ?_, fun h0 ↦ ?_,
    fun s hs ↦ ?_, fun s hs heq ↦ ?_, fun s hs hle ↦ ?_⟩
  · have hb := hraw.1 s.castSucc
    have hs1 := (fst_natAbs_le_idx_add_one hω s.castSucc).trans s.isLt
    refine ⟨hfst s ▸ hb.1, hfst s ▸ hs1, by rw [hsnd]; split_ifs <;> omega, ?_⟩
    by_cases hsame : (ω s.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs
    · have hne := hne_last s hsame; have ha2 := (hraw.1 (Fin.last n)).2.2.2
      rw [hsnd]; split_ifs with h <;> simp only [hsame, true_and, not_lt] at h <;> omega
    · rw [hsnd, ite_eq_right (fun h ↦ hsame h.1)]; exact snd_natAbs_le_of_last_ne hω hsame
  · simp only [Prod.mk.injEq, hfst, hsnd] at heq
    have h2eq : (ω s.castSucc).2.natAbs = (ω t.castSucc).2.natAbs := by
      have := hne_last s; have := hne_last t; have h2 := heq.2
      split_ifs at h2 with h1 h2' <;> omega
    exact Fin.castSucc_injective n (hraw.2.1 (Prod.ext heq.1 h2eq))
  · let z : Fin n := ⟨0, h0⟩; have h0eq := hraw.2.2.1 (Nat.zero_lt_succ n)
    have h2 : (ω z.castSucc).2 = 1 := by rcases h0eq with h | h <;> exact congrArg Prod.snd h
    have hdrop : dropLastShift ω z = ω z.castSucc := ite_eq_right fun h ↦ by
      have : (ω z.castSucc).2.natAbs = 1 := by simp [h2]
      omega
    simpa [z, hdrop] using h0eq
  · rw [hfst, hsup]; exact hraw.2.2.2.1 s.castSucc hs
  · rw [hfst, hsup] at heq; have h1 := hraw.2.2.2.2.1 s.castSucc hs heq
    dsimp [dropLastShift]; split_ifs with h <;> [have := hlast_gt1 s h.1; exact h1]; omega
  · rw [hfst, hsup] at hle; have hns1 : (ω s.castSucc).2.natAbs ≠ 1 :=
      fun h1 ↦ by have := ((hω.snd_natAbs_eq_one_iff s.castSucc).mp h1).2; omega
    have hgt1 : 1 < (ω s.castSucc).2.natAbs := by have := (hraw.1 s.castSucc).2.2.1; omega
    rcases exists_snd_natAbs hω s.castSucc (d := 1) hgt1 with ⟨v', hv1, hv2⟩
    by_cases hshift : (ω s.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs ∧
        (ω (Fin.last n)).2.natAbs < (ω s.castSucc).2.natAbs
    · have ha_gt1 := hlast_gt1 s hshift.1
      have hs0 : (dropLastShift ω s).2.natAbs = (ω s.castSucc).2.natAbs - 1 := by
        rw [hsnd, ite_eq_left hshift]
      rcases eq_or_lt_of_le (show (ω (Fin.last n)).2.natAbs ≤ (dropLastShift ω s).2.natAbs by
          omega) with ha_eq | ha_lt
      · rcases exists_snd_natAbs hω (Fin.last n) (d := 1) ha_gt1 with ⟨u', hu1, hu2⟩
        obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq (i := u').mpr fun h ↦ by rw [h] at hu2; omega
        exact ⟨u, eq_pred_of_abs _ u s (by rw [hfst, hfst, hu1]; exact (fst_eq_of_natAbs_eq hω
          hshift.1).symm) (by rw [hsnd, ite_eq_right (fun h ↦ by omega)]; omega) (by omega)⟩
      · obtain ⟨v, rfl⟩ := Fin.exists_castSucc_eq (i := v').mpr fun h ↦ by rw [h] at hv2; omega
        exact ⟨v, eq_pred_of_abs _ v s (by rw [hfst, hfst, hv1])
          (by rw [hsnd, ite_eq_left ⟨by rw [hv1, hshift.1], by omega⟩]; omega) (by omega)⟩
    · obtain ⟨v, rfl⟩ := Fin.exists_castSucc_eq (i := v').mpr fun h ↦
        hshift ⟨by rw [← hv1, h], by rw [h] at hv2; omega⟩
      exact ⟨v, eq_pred_of_abs _ v s (by rw [hfst, hfst, hv1])
        (by rw [hsnd, hsnd, ite_eq_right hshift, ite_eq_right (fun h ↦ hshift ⟨by rw [← hv1, h.1],
          by have := hne_last s (by rw [← hv1, h.1]); omega⟩)]; omega)
        (by rw [hsnd, ite_eq_right hshift]; exact hgt1.le)⟩

private theorem isTypeBRGWordFirst_insertNewMax {n : ℕ} {sgn : ℤ} (hsgn : sgn = -1 ∨ sgn = 1)
    {ω₀ : Fin n → ℤ × ℤ} (hω₀ : IsTypeBRGWordFirst ω₀) :
    IsTypeBRGWordFirst (insertNewMax sgn ω₀) := by
  have hraw := isTypeBRGWordFirst_iff.mp hω₀
  have hcast (s : Fin n) : insertNewMax sgn ω₀ s.castSucc = ω₀ s := Fin.snoc_castSucc ..
  have hM : Finset.univ.sup (fun s : Fin n ↦ (ω₀ s).1.natAbs) ≤ n :=
    Finset.sup_le fun s _ ↦ (hraw.1 s).2.1
  have ha1 : (insertNewMax sgn ω₀ (Fin.last n)).1.natAbs =
      Finset.univ.sup (fun s : Fin n ↦ (ω₀ s).1.natAbs) + 1 := by
    simp only [insertNewMax, Fin.snoc_last, Int.natAbs_mul,
      show sgn.natAbs = 1 by rcases hsgn with rfl | rfl <;> rfl, one_mul, Int.natAbs_natCast]
  have ha2 : (insertNewMax sgn ω₀ (Fin.last n)).2 = 1 := by simp [insertNewMax]
  have hsupL := sup_filter_lt_last_congr (f := fun v ↦ (insertNewMax sgn ω₀ v).1.natAbs)
    (g := fun v ↦ (ω₀ v).1.natAbs) (fun s ↦ congrArg (fun p ↦ p.1.natAbs) (hcast s))
  have hsupC (s : Fin n) := sup_filter_lt_castSucc_congr
    (f := fun v ↦ (insertNewMax sgn ω₀ v).1.natAbs) (g := fun v ↦ (ω₀ v).1.natAbs)
    (fun v ↦ congrArg (fun p ↦ p.1.natAbs) (hcast v)) s
  rw [isTypeBRGWordFirst_iff]; refine ⟨fun t ↦ ?_, fun t₁ t₂ heq ↦ ?_, fun _ ↦ ?_,
    fun t ht ↦ ?_, fun t ht heq ↦ ?_, fun t ht hle ↦ ?_⟩
  · induction t using Fin.lastCases with
    | last => rw [ha1, ha2, Int.natAbs_one]; omega
    | cast s => rw [hcast]; have := hraw.1 s; omega
  · have hne (s : Fin n) : (insertNewMax sgn ω₀ s.castSucc).1.natAbs ≠
        (insertNewMax sgn ω₀ (Fin.last n)).1.natAbs := by
      rw [hcast, ha1]; have := Finset.le_sup (f := fun v : Fin n ↦ (ω₀ v).1.natAbs)
        (Finset.mem_univ s); omega
    induction t₁ using Fin.lastCases <;> induction t₂ using Fin.lastCases
    · rfl
    · exact absurd (congrArg Prod.fst heq).symm (hne _)
    · exact absurd (congrArg Prod.fst heq) (hne _)
    · dsimp only at heq; rw [hcast, hcast] at heq; exact congrArg Fin.castSucc (hraw.2.1 heq)
  · cases n with
    | zero =>
      have h1 : (insertNewMax sgn ω₀ (Fin.last 0)).1.natAbs = 1 := by rw [ha1]; simp
      rw [show (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = Fin.last 0 from rfl]
      rcases Int.natAbs_eq (insertNewMax sgn ω₀ (Fin.last 0)).1 with h | h <;> [left; right] <;>
        exact Prod.ext (by omega) ha2
    | succ k =>
      rw [show (⟨0, Nat.zero_lt_succ (k + 1)⟩ : Fin (k + 2)) =
        (⟨0, k.zero_lt_succ⟩ : Fin (k + 1)).castSucc from rfl, hcast]
      exact hraw.2.2.1 k.zero_lt_succ
  · induction t using Fin.lastCases with
    | last => rw [hsupL, ha1]
    | cast s => rw [hcast, hsupC]; exact hraw.2.2.2.1 s ht
  · induction t using Fin.lastCases with
    | last => exact ha2
    | cast s => rw [hcast, hsupC] at heq; rw [hcast]; exact hraw.2.2.2.2.1 s ht heq
  · induction t using Fin.lastCases with
    | last => rw [hsupL, ha1] at hle; omega
    | cast s => rw [hcast, hsupC] at hle; rcases hraw.2.2.2.2.2 s ht hle with ⟨v, hv⟩
                exact ⟨v.castSucc, by rw [hcast, hcast]; exact hv⟩

private theorem isTypeBRGWordFirst_insertShift {n : ℕ} {ω₀ : Fin n → ℤ × ℤ}
    (hω₀ : IsTypeBRGWordFirst ω₀) (u : Fin n) (b : Bool) :
    IsTypeBRGWordFirst (insertShift ω₀ u b) := by
  have hraw := isTypeBRGWordFirst_iff.mp hω₀; have hu := hraw.1 u
  have hfst := insertShift_fst ω₀ u b; have hsnd := insertShift_snd_natAbs ω₀ u b
  have hlast_abs := insertShift_last_snd_natAbs ω₀ u b
  have hlast_fst : (insertShift ω₀ u b (Fin.last n)).1 = (ω₀ u).1 := by simp [insertShift]
  have hsupL := sup_filter_lt_last_congr (f := fun v ↦ (insertShift ω₀ u b v).1.natAbs)
    (g := fun v ↦ (ω₀ v).1.natAbs) (fun s ↦ congrArg Int.natAbs (hfst s))
  have hsupC (s : Fin n) := sup_filter_lt_castSucc_congr
    (f := fun v ↦ (insertShift ω₀ u b v).1.natAbs) (g := fun v ↦ (ω₀ v).1.natAbs)
    (fun v ↦ congrArg Int.natAbs (hfst v)) s
  have hM : (ω₀ u).1.natAbs ≤ Finset.univ.sup (fun v : Fin n ↦ (ω₀ v).1.natAbs) :=
    Finset.le_sup (f := fun v : Fin n ↦ (ω₀ v).1.natAbs) (Finset.mem_univ u)
  rw [isTypeBRGWordFirst_iff]; refine ⟨fun t ↦ ?_, fun t₁ t₂ heq ↦ ?_, fun _ ↦ ?_,
    fun t ht ↦ ?_, fun t ht heq ↦ ?_, fun t ht hle ↦ ?_⟩
  · induction t using Fin.lastCases with
    | last => rw [hlast_fst, hlast_abs]; omega
    | cast s => have := hraw.1 s; rw [hfst, hsnd]; split_ifs <;> omega
  · have hne (s : Fin n) :
        ((insertShift ω₀ u b s.castSucc).1.natAbs, (insertShift ω₀ u b s.castSucc).2.natAbs) ≠
        ((insertShift ω₀ u b (Fin.last n)).1.natAbs, (insertShift ω₀ u b (Fin.last n)).2.natAbs)
        := fun h ↦ by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2
      rw [hfst, hlast_fst] at h1; rw [hsnd, hlast_abs] at h2; split_ifs at h2 <;> omega
    induction t₁ using Fin.lastCases <;> induction t₂ using Fin.lastCases
    · rfl
    · exact absurd heq.symm (hne _)
    · exact absurd heq (hne _)
    · rename_i s₁ s₂; simp only [Prod.mk.injEq, hfst, hsnd] at heq
      have h2eq : (ω₀ s₁).2.natAbs = (ω₀ s₂).2.natAbs := by
        have h2 := heq.2; split_ifs at h2 with h1 h2' <;> omega
      exact congrArg Fin.castSucc (hraw.2.1 (Prod.ext heq.1 h2eq))
  · cases n with
    | zero => exact u.elim0
    | succ k =>
      let z : Fin (k + 1) := ⟨0, k.zero_lt_succ⟩; have hz := hraw.2.2.1 k.zero_lt_succ
      have h2 : (ω₀ z).2 = 1 := by rcases hz with h | h <;> exact congrArg Prod.snd h
      have hdrop : insertShift ω₀ u b z.castSucc = ω₀ z := by
        dsimp only [insertShift]; rw [Fin.snoc_castSucc, ite_eq_right fun h ↦ by
          change (ω₀ z).1.natAbs = (ω₀ u).1.natAbs ∧ (ω₀ u).2.natAbs < (ω₀ z).2.natAbs at h
          rw [h2, Int.natAbs_one] at h; omega]
      rw [show (⟨0, Nat.zero_lt_succ (k + 1)⟩ : Fin (k + 2)) = z.castSucc from rfl, hdrop]
      exact hz
  · induction t using Fin.lastCases with
    | last => rw [hsupL, hlast_fst]; omega
    | cast s => rw [hfst, hsupC]; exact hraw.2.2.2.1 s ht
  · induction t using Fin.lastCases with
    | last => rw [hsupL, hlast_fst] at heq; omega
    | cast s =>
      rw [hfst, hsupC] at heq; have hs1 := hraw.2.2.2.2.1 s ht heq
      dsimp only [insertShift]; rw [Fin.snoc_castSucc, ite_eq_right fun h ↦ by
        change (ω₀ s).1.natAbs = (ω₀ u).1.natAbs ∧ (ω₀ u).2.natAbs < (ω₀ s).2.natAbs at h
        simp [hs1] at h; omega]; exact hs1
  · induction t using Fin.lastCases with
    | last => exact ⟨u.castSucc, eq_pred_of_abs _ u.castSucc (Fin.last n)
        (by rw [hfst, hlast_fst]) (by rw [hsnd, ite_eq_right (by omega), hlast_abs]; omega)
        (by omega)⟩
    | cast s =>
      rw [hfst, hsupC] at hle; rcases hraw.2.2.2.2.2 s ht hle with ⟨v, hv⟩
      have hs2 := (hraw.1 s).2.2.1
      have hv1 : (ω₀ v).1 = (ω₀ s).1 := by rcases hv with h | h <;> simp [h]
      have hv2 : (ω₀ v).2.natAbs = (ω₀ s).2.natAbs - 1 := by
        have hsub : ((ω₀ s).2.natAbs : ℤ) - 1 = (((ω₀ s).2.natAbs - 1 : ℕ) : ℤ) := by omega
        rcases hv with h | h <;> (rw [h]; dsimp only)
        · rw [hsub, Int.natAbs_natCast]
        · rw [Int.natAbs_neg, hsub, Int.natAbs_natCast]
      by_cases hshift : (ω₀ s).1.natAbs = (ω₀ u).1.natAbs ∧ (ω₀ u).2.natAbs < (ω₀ s).2.natAbs
      · have hs_abs : (insertShift ω₀ u b s.castSucc).2.natAbs = (ω₀ s).2.natAbs + 1 := by
          rw [hsnd, ite_eq_left hshift]
        rcases eq_or_lt_of_le (show (ω₀ u).2.natAbs + 1 ≤ (ω₀ s).2.natAbs by omega) with hm | hm
        · exact ⟨Fin.last n, eq_pred_of_abs _ (Fin.last n) s.castSucc (by
            rw [hfst, hlast_fst]; exact fst_eq_of_natAbs_eq hω₀ hshift.1.symm)
            (by rw [hlast_abs, hs_abs]; omega) (by omega)⟩
        · exact ⟨v.castSucc, eq_pred_of_abs _ v.castSucc s.castSucc (by rw [hfst, hfst, hv1])
            (by rw [hsnd, hs_abs, ite_eq_left ⟨by rw [hv1, hshift.1], by omega⟩]; omega)
            (by omega)⟩
      · exact ⟨v.castSucc, eq_pred_of_abs _ v.castSucc s.castSucc (by rw [hfst, hfst, hv1])
          (by rw [hsnd, hsnd, ite_eq_right hshift, ite_eq_right fun h ↦ hshift
            ⟨by rw [← h.1, hv1], by omega⟩]; omega)
          (by rw [hsnd, ite_eq_right hshift]; exact hs2)⟩

private theorem dropLastShift_insertShift {n : ℕ} {ω₀ : Fin n → ℤ × ℤ} (u : Fin n) (b : Bool) :
    dropLastShift (insertShift ω₀ u b) = ω₀ := by
  funext s; dsimp only [dropLastShift]; rw [insertShift_last_snd_natAbs]
  simp only [insertShift, Fin.snoc_last, Fin.snoc_castSucc]
  by_cases h : (ω₀ s).1.natAbs = (ω₀ u).1.natAbs ∧ (ω₀ u).2.natAbs < (ω₀ s).2.natAbs
  · rw [ite_eq_left h]; dsimp only
    rw [ite_eq_left ⟨h.1, by simp only [absExpand]; split_ifs <;> omega⟩]
    simp only [absExpand, absShrink]; split_ifs <;> exact Prod.ext rfl (by omega)
  · rw [ite_eq_right h]; exact ite_eq_right (fun h' ↦ h ⟨h'.1, by omega⟩)

private theorem insertShift_dropLastShift {n : ℕ} {ω : Fin (n + 1) → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) (hgt : 1 < (ω (Fin.last n)).2.natAbs) :
    ∃ (u : Fin n) (b : Bool), insertShift (dropLastShift ω) u b = ω := by
  have hraw := isTypeBRGWordFirst_iff.mp hω
  rcases exists_snd_natAbs hω (Fin.last n) (d := 1) hgt with ⟨u', hu1, hu2⟩
  obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq (i := u').mpr fun heq ↦ by rw [heq] at hu2; omega
  have hu_drop : dropLastShift ω u = ω u.castSucc := ite_eq_right (fun h ↦ by omega)
  refine ⟨u, decide ((ω (Fin.last n)).2 < 0), funext fun t ↦ ?_⟩
  induction t using Fin.lastCases with
  | last =>
    simp only [insertShift, Fin.snoc_last, hu_drop, hu1, hu2]; refine Prod.ext rfl ?_
    by_cases hneg : (ω (Fin.last n)).2 < 0 <;> simp [hneg] <;> omega
  | cast s =>
    simp only [insertShift, Fin.snoc_castSucc, hu_drop, hu1, hu2]
    by_cases h : (ω s.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs ∧
        (ω (Fin.last n)).2.natAbs < (ω s.castSucc).2.natAbs
    · rw [show dropLastShift ω s = ((ω s.castSucc).1, absShrink (ω s.castSucc).2) from
        ite_eq_left h]; dsimp only
      rw [ite_eq_left ⟨h.1, by simp only [absShrink]; split_ifs <;> omega⟩]
      simp only [absExpand, absShrink]; split_ifs <;> exact Prod.ext rfl (by omega)
    · have hs_ne : (ω s.castSucc).1.natAbs = (ω (Fin.last n)).1.natAbs →
          (ω s.castSucc).2.natAbs ≠ (ω (Fin.last n)).2.natAbs :=
        fun h1 h2 ↦ (Fin.castSucc_lt_last s).ne (hraw.2.1 (Prod.ext h1 h2))
      rw [show dropLastShift ω s = ω s.castSucc from ite_eq_right h]
      exact ite_eq_right fun h' ↦ h ⟨h'.1, by have := h'.2; have := hs_ne h'.1; omega⟩

private theorem negLabels_insertNewMax {n : ℕ} {sgn : ℤ} (hsgn : sgn = -1 ∨ sgn = 1)
    {ω₀ : Fin n → ℤ × ℤ} (hω₀ : IsTypeBRGWordFirst ω₀) :
    typeBRGWordFirstNegLabels (insertNewMax sgn ω₀) =
      typeBRGWordFirstNegLabels ω₀ + (if sgn < 0 then 1 else 0) := by
  rw [(isTypeBRGWordFirst_insertNewMax hsgn hω₀).typeBRGWordFirstNegLabels_eq_card_filter,
    hω₀.typeBRGWordFirstNegLabels_eq_card_filter, card_filter_fin_succ]
  congr 1; · congr 1; ext s; simp [insertNewMax]
  · simp only [insertNewMax, Fin.snoc_last]; rcases hsgn with rfl | rfl <;> simp <;> omega

private theorem negLabels_insertShift {n : ℕ} {ω₀ : Fin n → ℤ × ℤ}
    (hω₀ : IsTypeBRGWordFirst ω₀) (u : Fin n) (b : Bool) :
    typeBRGWordFirstNegLabels (insertShift ω₀ u b) = typeBRGWordFirstNegLabels ω₀ := by
  have hraw := isTypeBRGWordFirst_iff.mp hω₀
  rw [(isTypeBRGWordFirst_insertShift hω₀ u b).typeBRGWordFirstNegLabels_eq_card_filter,
    hω₀.typeBRGWordFirstNegLabels_eq_card_filter, card_filter_fin_succ, ite_eq_right (by
      simp only [insertShift, Fin.snoc_last]; have := (hraw.1 u).2.2.1
      rintro ⟨_, h2⟩; split_ifs at h2 <;> omega), add_zero]
  congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, insertShift,
    Fin.snoc_castSucc]; have hs0 : (ω₀ s).2 ≠ 0 := by have := (hraw.1 s).2.2.1; omega
  split_ifs
  · have hne : absExpand (ω₀ s).2 ≠ 1 := by dsimp [absExpand]; split_ifs <;> omega
    simp [hne, show (ω₀ s).2 ≠ 1 by have := (hraw.1 u).2.2.1; omega]
  · rfl

private theorem sfinv_insertNewMax {n : ℕ} {sgn : ℤ} (hsgn : sgn = -1 ∨ sgn = 1)
    {ω₀ : Fin n → ℤ × ℤ} : sfinv (insertNewMax sgn ω₀) = sfinv ω₀ := by
  have ha1 : (insertNewMax sgn ω₀ (Fin.last n)).1.natAbs =
      Finset.univ.sup (fun s : Fin n ↦ (ω₀ s).1.natAbs) + 1 := by
    simp only [insertNewMax, Fin.snoc_last, Int.natAbs_mul,
      show sgn.natAbs = 1 by rcases hsgn with rfl | rfl <;> rfl, one_mul, Int.natAbs_natCast]
  have ha2 : (insertNewMax sgn ω₀ (Fin.last n)).2 = 1 := by simp [insertNewMax]
  have hinv : invB (insertNewMax sgn ω₀) = invB ω₀ := by
    rw [invB_def, invB_def, card_filter_lt_fin_succ (R := fun i j ↦
      absLexLT (insertNewMax sgn ω₀ j) (insertNewMax sgn ω₀ i)), show #{s : Fin n |
        absLexLT (insertNewMax sgn ω₀ (Fin.last n)) (insertNewMax sgn ω₀ s.castSucc)} = 0 from by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _ habs
      have hle := (absLexLT_iff.mp habs).1
      rw [absLexLE_iff, ha1] at hle; simp only [insertNewMax, Fin.snoc_castSucc] at hle
      have := Finset.le_sup (f := fun v : Fin n ↦ (ω₀ v).1.natAbs) (Finset.mem_univ s); omega,
      add_zero]
    congr 1; ext p; simp [insertNewMax]
  rw [sfinv_def, sfinv_def, finv_def, finv_def, hinv, negStat_def, negStat_def, nl_def, nl_def,
    card_filter_fin_succ, card_filter_fin_succ, ha2, ite_eq_right (by omega),
    ite_eq_right (by omega)]; simp [insertNewMax]

private def rankAbove {n : ℕ} (ω₀ : Fin n → ℤ × ℤ) (u : Fin n) : ℕ :=
  #{s : Fin n | pairLexLT ((ω₀ u).1.natAbs, (ω₀ u).2.natAbs) ((ω₀ s).1.natAbs, (ω₀ s).2.natAbs)}

private theorem sfinv_insertShift {n : ℕ} {ω₀ : Fin n → ℤ × ℤ} (hω₀ : IsTypeBRGWordFirst ω₀)
    (u : Fin n) (b : Bool) : sfinv (insertShift ω₀ u b) =
      sfinv ω₀ + (2 * rankAbove ω₀ u + (if b then 1 else 0) + 1) := by
  have hraw := isTypeBRGWordFirst_iff.mp hω₀
  have hω_inj := (isTypeBRGWordFirst_iff.mp (isTypeBRGWordFirst_insertShift hω₀ u b)).2.1
  let ω := insertShift ω₀ u b; have hfst := insertShift_fst ω₀ u b
  have hsnd := insertShift_snd_natAbs ω₀ u b; have hlast2 := insertShift_last_snd_natAbs ω₀ u b
  have hinv : invB ω = invB ω₀ + rankAbove ω₀ u := by
    rw [invB_def, invB_def, card_filter_lt_fin_succ (R := fun i j ↦ absLexLT (ω j) (ω i)),
      rankAbove]; congr 1
    · congr 1; ext ⟨s, t⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hst ↦ ?_
      rw [absLexLT_iff_pairLexLT_of_natAbs_ne (fun h ↦ hst.ne (Fin.castSucc_injective n
          (hω_inj h)).symm), absLexLT_iff_pairLexLT_of_natAbs_ne (fun h ↦ hst.ne
          (hraw.2.1 h).symm), pairLexLT_iff, pairLexLT_iff, hfst, hfst, hsnd, hsnd]
      split_ifs <;> constructor <;> intro h <;> omega
    · congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [absLexLT_iff_pairLexLT_of_natAbs_ne (fun h ↦ (Fin.castSucc_lt_last s).ne
          (hω_inj h).symm), pairLexLT_iff, pairLexLT_iff, show (ω (Fin.last n)).1.natAbs =
          (ω₀ u).1.natAbs by simp [ω, insertShift], hlast2, hfst, hsnd]
      split_ifs <;> constructor <;> intro h <;> omega
  have hneg : negStat ω = negStat ω₀ + (if b then 1 else 0) := by
    rw [negStat_def, negStat_def, card_filter_fin_succ]; congr 1
    · congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ω, insertShift,
        Fin.snoc_castSucc]; split_ifs
      · simp only [absExpand]; split_ifs <;> omega
      · rfl
    · have hlt : (ω (Fin.last n)).2 < 0 ↔ b = true := by
        simp only [ω, insertShift, Fin.snoc_last]; cases b <;>
          simp only [Bool.false_eq_true, ↓reduceIte, iff_false, iff_true, not_lt] <;> omega
      exact if_congr (by simp [hlt]) rfl rfl
  have hnl : nl ω = nl ω₀ + 1 := by
    rw [nl_def, nl_def, card_filter_fin_succ, ite_eq_left (by
      simp only [ω, insertShift, Fin.snoc_last]; have := (hraw.1 u).2.2.1; split_ifs <;> omega)]
    congr 2; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ω, insertShift,
      Fin.snoc_castSucc]; have hs0 : (ω₀ s).2 ≠ 0 := by have := (hraw.1 s).2.2.1; omega
    split_ifs
    · have := (hraw.1 u).2.2.1; have hne : absExpand (ω₀ s).2 ≠ 1 := by
        dsimp [absExpand]; split_ifs <;> omega
      simp [hne, show (ω₀ s).2 ≠ 1 by omega]
    · rfl
  rw [sfinv_def, sfinv_def, finv_def, finv_def, hinv, hneg, hnl]; omega

private theorem sum_rankAbove_q {A : Type*} [Semiring A] (q : A) {n : ℕ}
    {ω₀ : Fin n → ℤ × ℤ} (hω₀ : IsTypeBRGWordFirst ω₀) :
    1 + (∑ u : Fin n, ∑ b : Bool, q ^ (2 * rankAbove ω₀ u + (if b then 1 else 0) + 1)) =
      QAnalogue.qInt q (2 * n + 1) := by
  have hinj_key := (isTypeBRGWordFirst_iff.mp hω₀).2.1
  let key : Fin n → ℕ × ℕ := fun u ↦ ((ω₀ u).1.natAbs, (ω₀ u).2.natAbs)
  have hlt_n (u : Fin n) : rankAbove ω₀ u < n := by
    have hss : Finset.univ.filter (fun s ↦ pairLexLT (key u) (key s)) ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun h ↦ pairLexLT_irrefl (key u)
        (Finset.mem_filter.mp (Finset.eq_univ_iff_forall.mp h u)).2
    simpa [rankAbove, key] using Finset.card_lt_card hss
  have hlt_rank {a b : Fin n} (hab : pairLexLT (key a) (key b)) :
      rankAbove ω₀ b < rankAbove ω₀ a :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          pairLexLT_trans hab (Finset.mem_filter.mp hs).2⟩, fun heq ↦ by
        have hb : b ∈ Finset.univ.filter (fun s ↦ pairLexLT (key a) (key s)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
        rw [← heq] at hb; exact pairLexLT_irrefl _ (Finset.mem_filter.mp hb).2⟩)
  have hinj_rank : Function.Injective (rankAbove ω₀) := fun u v huv ↦ by
    by_contra hne
    have hneq : (key u).1 ≠ (key v).1 ∨ (key u).2 ≠ (key v).2 := by
      by_contra h; push Not at h; exact hne (hinj_key (Prod.ext h.1 h.2))
    rcases pairLexLE_total (key u) (key v) with hle | hle <;> rw [pairLexLE_iff] at hle
    · have := hlt_rank (a := u) (b := v)
        (pairLexLT_iff.mpr (by rcases hneq with h1 | h2 <;> omega)); omega
    · have := hlt_rank (a := v) (b := u)
        (pairLexLT_iff.mpr (by rcases hneq with h1 | h2 <;> omega)); omega
  have himage : (Finset.univ : Finset (Fin n)).image (rankAbove ω₀) = Finset.range n :=
    Finset.eq_of_subset_of_card_le (fun _ hℓ ↦ by
        rcases Finset.mem_image.mp hℓ with ⟨u, _, rfl⟩; exact Finset.mem_range.mpr (hlt_n u))
      (by rw [Finset.card_image_of_injective _ hinj_rank, Finset.card_univ, Fintype.card_fin,
        Finset.card_range])
  simp_rw [show ∀ ℓ : ℕ, (∑ b : Bool, q ^ (2 * ℓ + (if b then 1 else 0) + 1)) =
      q ^ (2 * ℓ + 1) + q ^ (2 * ℓ + 2) from fun ℓ ↦ by simp [add_comm (q ^ (2 * ℓ + 2))]]
  rw [← Finset.sum_image (f := fun ℓ ↦ q ^ (2 * ℓ + 1) + q ^ (2 * ℓ + 2))
    (fun _ _ _ _ h ↦ hinj_rank h), himage]
  clear hinj_key hlt_n hlt_rank hinj_rank himage key ω₀ hω₀
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    conv_rhs => rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, QAnalogue.qInt_succ,
      QAnalogue.qInt_succ]
    rw [add_assoc]

private theorem sum_filter_last_snd_eq_one {A : Type*} [Semiring A] (q : A) (n m k' : ℕ)
    (sgn : ℤ) (hsgn : sgn = -1 ∨ sgn = 1) (hm : m = k' + (if sgn < 0 then 1 else 0)) :
    ∑ ω ∈ (typeBRGWordsFirst (n + 1) m).filter
        (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧ (sgn < 0 ↔ (ω (Fin.last n)).1 < 0)), q ^ sfinv ω =
      qShiftedStirlingFirstB q n k' := by
  have hrec {ω : Fin (n + 1) → ℤ × ℤ} (hω : IsTypeBRGWordFirst ω)
      (h1 : (ω (Fin.last n)).2 = 1) (hiff : sgn < 0 ↔ (ω (Fin.last n)).1 < 0) :
      insertNewMax sgn (Fin.init ω) = ω := by
    have hmax := ((hω.snd_natAbs_eq_one_iff (Fin.last n)).mp (by simp [h1])).2
    rw [sup_filter_lt_last_congr (g := fun v ↦ (Fin.init ω v).1.natAbs) (fun _ ↦ rfl)] at hmax
    funext t; induction t using Fin.lastCases with
    | last =>
      simp only [insertNewMax, Fin.snoc_last]; refine Prod.ext ?_ h1.symm
      have hnz : (ω (Fin.last n)).1 ≠ 0 := by
        have := ((isTypeBRGWordFirst_iff.mp hω).1 (Fin.last n)).1; omega
      rcases hsgn with rfl | rfl
      · have : (ω (Fin.last n)).1 < 0 := hiff.mp (by omega); omega
      · have : ¬ (ω (Fin.last n)).1 < 0 := mt hiff.mpr (by omega); omega
    | cast s => simp [insertNewMax]; rfl
  have hdrop_eq {ω : Fin (n + 1) → ℤ × ℤ} (hω : IsTypeBRGWordFirst ω)
      (h1 : (ω (Fin.last n)).2 = 1) : dropLastShift ω = Fin.init ω := by
    have heq := ((hω.snd_natAbs_eq_one_iff (Fin.last n)).mp (by simp [h1])).2
    funext s; dsimp only [dropLastShift, Fin.init]
    have := Finset.le_sup (s := Finset.univ.filter (· < Fin.last n)) (f := fun v ↦ (ω v).1.natAbs)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last s⟩)
    exact ite_eq_right (fun h ↦ by omega)
  rw [qShiftedStirlingFirstB_def]; refine Finset.sum_bij (fun ω _ ↦ Fin.init ω) ?_ ?_ ?_ ?_
  · intro ω hω; rcases Finset.mem_filter.mp hω with ⟨hmem, h1, hsgn_iff⟩
    rcases mem_typeBRGWordsFirst.mp hmem with ⟨hv, hneg⟩
    have hdrop := isTypeBRGWordFirst_dropLastShift hv; rw [hdrop_eq hv h1] at hdrop
    refine mem_typeBRGWordsFirst.mpr ⟨hdrop, ?_⟩
    rw [hv.typeBRGWordFirstNegLabels_eq_card_filter, card_filter_fin_succ] at hneg
    rw [hdrop.typeBRGWordFirstNegLabels_eq_card_filter]
    have hlast : (if (ω (Fin.last n)).1 < 0 ∧ (ω (Fin.last n)).2 = 1 then 1 else 0) =
        if sgn < 0 then 1 else 0 := by
      by_cases hs : sgn < 0
      · rw [ite_eq_left ⟨hsgn_iff.mp hs, h1⟩, ite_eq_left hs]
      · rw [ite_eq_right (fun h ↦ hs (hsgn_iff.mpr h.1)), ite_eq_right hs]
    change _ = k'; have : #{s : Fin n | (Fin.init ω s).1 < 0 ∧ (Fin.init ω s).2 = 1} =
        #{s : Fin n | (ω s.castSucc).1 < 0 ∧ (ω s.castSucc).2 = 1} := rfl; omega
  · intro ω₁ hω₁ ω₂ hω₂ heq
    rcases Finset.mem_filter.mp hω₁ with ⟨hm₁, h1₁, hiff₁⟩
    rcases Finset.mem_filter.mp hω₂ with ⟨hm₂, h1₂, hiff₂⟩
    rw [← hrec (mem_typeBRGWordsFirst.mp hm₁).1 h1₁ hiff₁,
      ← hrec (mem_typeBRGWordsFirst.mp hm₂).1 h1₂ hiff₂, heq]
  · intro ω₀ hω₀; rcases mem_typeBRGWordsFirst.mp hω₀ with ⟨hv₀, hneg₀⟩
    have hneg := negLabels_insertNewMax hsgn hv₀; rw [hneg₀, ← hm] at hneg
    refine ⟨insertNewMax sgn ω₀, Finset.mem_filter.mpr ⟨mem_typeBRGWordsFirst.mpr
        ⟨isTypeBRGWordFirst_insertNewMax hsgn hv₀, hneg⟩, by simp [insertNewMax],
        by simp only [insertNewMax, Fin.snoc_last]; rcases hsgn with rfl | rfl <;> simp <;> omega⟩,
      funext fun s ↦ by simp [Fin.init, insertNewMax]⟩
  · intro ω hω; rcases Finset.mem_filter.mp hω with ⟨hmem, h1, hiff⟩
    conv_lhs => rw [← hrec (mem_typeBRGWordsFirst.mp hmem).1 h1 hiff, sfinv_insertNewMax hsgn]

private theorem qShiftedStirlingFirstB_succ_partition {A : Type*} [Semiring A]
    (q : A) (n m : ℕ) : qShiftedStirlingFirstB q (n + 1) m =
      (∑ ω ∈ (typeBRGWordsFirst (n + 1) m).filter
          (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧ (ω (Fin.last n)).1 < 0), q ^ sfinv ω) +
        QAnalogue.qInt q (2 * n + 1) * qShiftedStirlingFirstB q n m := by
  rw [qShiftedStirlingFirstB_def]; let S := typeBRGWordsFirst (n + 1) m
  have hpart1 := (Finset.sum_filter_add_sum_filter_not S
    (fun ω ↦ (ω (Fin.last n)).2 = 1) (fun ω ↦ q ^ sfinv ω)).symm
  have hpart2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun ω ↦ (ω (Fin.last n)).2 = 1))
    (fun ω ↦ (ω (Fin.last n)).1 < 0) (fun ω ↦ q ^ sfinv ω)).symm
  simp only [Finset.filter_filter] at hpart2
  have hSb1_eq : ∑ ω ∈ S.filter (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧ ¬ (ω (Fin.last n)).1 < 0),
      q ^ sfinv ω = qShiftedStirlingFirstB q n m := by
    rw [show S.filter (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧ ¬ (ω (Fin.last n)).1 < 0) =
      S.filter (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧ ((1 : ℤ) < 0 ↔ (ω (Fin.last n)).1 < 0))
      from by ext ω; simp]
    exact sum_filter_last_snd_eq_one q n m m 1 (Or.inr rfl) (by simp)
  have hSb2_eq : ∑ ω ∈ S.filter (fun ω ↦ (ω (Fin.last n)).2 ≠ 1), q ^ sfinv ω =
      ∑ ω₀ ∈ typeBRGWordsFirst n m, ∑ u : Fin n, ∑ b : Bool,
        q ^ (sfinv ω₀ + (2 * rankAbove ω₀ u + (if b then 1 else 0) + 1)) := by
    have hprod : ∑ x ∈ typeBRGWordsFirst n m ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ
          (Finset.univ : Finset Bool),
        q ^ (sfinv x.1 + (2 * rankAbove x.1 x.2.1 + (if x.2.2 then 1 else 0) + 1)) =
        ∑ ω₀ ∈ typeBRGWordsFirst n m, ∑ u : Fin n, ∑ b : Bool,
          q ^ (sfinv ω₀ + (2 * rankAbove ω₀ u + (if b then 1 else 0) + 1)) := by
      rw [Finset.sum_product]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_product _ _ _
    rw [← hprod]; symm; refine Finset.sum_bij (fun x _ ↦ insertShift x.1 x.2.1 x.2.2) ?_ ?_ ?_ ?_
    · rintro ⟨ω₀, u, b⟩ hx; rcases Finset.mem_product.mp hx with ⟨hx1, _⟩; dsimp only at hx1
      rcases mem_typeBRGWordsFirst.mp hx1 with ⟨hv₀, hneg₀⟩
      exact Finset.mem_filter.mpr ⟨mem_typeBRGWordsFirst.mpr
        ⟨isTypeBRGWordFirst_insertShift hv₀ u b, (negLabels_insertShift hv₀ u b).trans hneg₀⟩, by
        simp only [insertShift, Fin.snoc_last]; have := (isTypeBRGWordFirst_iff.mp hv₀).1 u
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
    · rintro ⟨ω₀₁, u₁, b₁⟩ hx₁ ⟨ω₀₂, u₂, b₂⟩ _ heq
      have hv₁ := (mem_typeBRGWordsFirst.mp (Finset.mem_product.mp hx₁).1).1
      obtain rfl : ω₀₁ = ω₀₂ := by
        simpa [dropLastShift_insertShift] using congrArg dropLastShift heq
      have h1 : (ω₀₁ u₁).1.natAbs = (ω₀₁ u₂).1.natAbs := by
        simpa [insertShift] using congrArg (fun ω ↦ (ω (Fin.last n)).1.natAbs) heq
      have h2 : (ω₀₁ u₁).2.natAbs + 1 = (ω₀₁ u₂).2.natAbs + 1 := by
        rw [← insertShift_last_snd_natAbs ω₀₁ u₁ b₁,
          ← insertShift_last_snd_natAbs ω₀₁ u₂ b₂, heq]
      obtain rfl : u₁ = u₂ :=
        (isTypeBRGWordFirst_iff.mp hv₁).2.1 (Prod.ext h1 (Nat.succ_inj.mp h2))
      have hlast2 := congrArg (fun ω ↦ (ω (Fin.last n)).2) heq
      simp only [insertShift, Fin.snoc_last] at hlast2
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast2 <;>
        first | rfl | omega
    · intro ω hω; rcases Finset.mem_filter.mp hω with ⟨hmem, hne1⟩
      rcases mem_typeBRGWordsFirst.mp hmem with ⟨hv, hneg⟩
      have hgt1 : 1 < (ω (Fin.last n)).2.natAbs := by
        have := ((isTypeBRGWordFirst_iff.mp hv).1 (Fin.last n)).2.2.1
        have : (ω (Fin.last n)).2.natAbs ≠ 1 :=
          fun h ↦ hne1 ((hv.snd_natAbs_eq_one_iff (Fin.last n)).mp h).1; omega
      rcases insertShift_dropLastShift hv hgt1 with ⟨u, b, heq⟩
      have hdrop := isTypeBRGWordFirst_dropLastShift hv
      refine ⟨(dropLastShift ω, u, b), Finset.mem_product.mpr ⟨mem_typeBRGWordsFirst.mpr
        ⟨hdrop, by have h1 := negLabels_insertShift hdrop u b; rw [heq, hneg] at h1
                   exact h1.symm⟩,
        Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_univ b⟩⟩, heq⟩
    · rintro ⟨ω₀, u, b⟩ hx; rcases Finset.mem_product.mp hx with ⟨hx1, _⟩; dsimp only at hx1
      rw [sfinv_insertShift (mem_typeBRGWordsFirst.mp hx1).1 u b]
  rw [hpart1, hpart2, add_assoc, hSb1_eq, hSb2_eq, qShiftedStirlingFirstB_def,
    ← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun ω₀ hω₀ ↦ ?_
  simp_rw [pow_add q (sfinv ω₀), ← Finset.mul_sum]
  rw [← mul_one_add (q ^ sfinv ω₀), sum_rankAbove_q q (mem_typeBRGWordsFirst.mp hω₀).1,
    QAnalogue.qInt_def, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_add, ← pow_add, add_comm]

/-- Column-zero recurrence $ss_q^B(n + 1, 0) = [2n + 1]_q \, ss_q^B(n, 0)$ over any semiring
`A`. -/
theorem qShiftedStirlingFirstB_succ_zero_rec {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    qShiftedStirlingFirstB q (n + 1) 0 =
      QAnalogue.qInt q (2 * n + 1) * qShiftedStirlingFirstB q n 0 := by
  rw [qShiftedStirlingFirstB_succ_partition, show (typeBRGWordsFirst (n + 1) 0).filter
      (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧ (ω (Fin.last n)).1 < 0) = ∅ from by
    rw [Finset.filter_eq_empty_iff]; intro ω hω hcond
    rcases mem_typeBRGWordsFirst.mp hω with ⟨hv, hneg⟩
    rw [hv.typeBRGWordFirstNegLabels_eq_card_filter, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at hneg
    exact hneg (Finset.mem_univ (Fin.last n)) ⟨hcond.2, hcond.1⟩, Finset.sum_empty, zero_add]

/-- Proposition 5.3: triangular recurrence $ss_q^B(n + 1, k + 1) = ss_q^B(n, k) +
[2n + 1]_q \, ss_q^B(n, k + 1)$ over any semiring `A`. -/
theorem qShiftedStirlingFirstB_succ_succ {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    qShiftedStirlingFirstB q (n + 1) (k + 1) = qShiftedStirlingFirstB q n k +
      QAnalogue.qInt q (2 * n + 1) * qShiftedStirlingFirstB q n (k + 1) := by
  rw [qShiftedStirlingFirstB_succ_partition]; congr 1
  rw [show (typeBRGWordsFirst (n + 1) (k + 1)).filter
      (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧ (ω (Fin.last n)).1 < 0) =
      (typeBRGWordsFirst (n + 1) (k + 1)).filter (fun ω ↦ (ω (Fin.last n)).2 = 1 ∧
        ((-1 : ℤ) < 0 ↔ (ω (Fin.last n)).1 < 0)) from by ext ω; simp]
  exact sum_filter_last_snd_eq_one q n (k + 1) k (-1) (Or.inl rfl) (by simp)

/-- Column-zero evaluation $ss_q^B(n, 0) = \prod_{j = 0}^{n - 1} [2j + 1]_q$ over any
commutative semiring `A`. -/
theorem qShiftedStirlingFirstB_zero_right {A : Type*} [CommSemiring A] (q : A) (n : ℕ) :
    qShiftedStirlingFirstB q n 0 = ∏ j ∈ Finset.range n, QAnalogue.qInt q (2 * j + 1) := by
  induction n with
  | zero => simp [qShiftedStirlingFirstB_zero]
  | succ n ih => rw [qShiftedStirlingFirstB_succ_zero_rec, ih, Finset.prod_range_succ, mul_comm]

/-! ### Transition polynomial identity and $q = 1$ bridge -/

/-- Proposition 5.5: transition-polynomial generating function
$\prod_{j = 0}^{n - 1} (X + [2j + 1]_q) = \sum_{k = 0}^n ss_q^B(n, k)\, X^k$ in $A[X]$ over any
commutative semiring `A`. -/
theorem prod_X_add_C_qInt_eq_sum_qShiftedStirlingFirstB
    {A : Type*} [CommSemiring A] (q : A) (n : ℕ) :
    ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (QAnalogue.qInt q (2 * j + 1))) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (qShiftedStirlingFirstB q n k) * (Polynomial.X : A[X]) ^ k := by
  induction n with
  | zero => simp [qShiftedStirlingFirstB_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← pow_succ,
      show ∀ k, Polynomial.C (qShiftedStirlingFirstB q n k) *
        ((Polynomial.X : A[X]) ^ k * Polynomial.C (QAnalogue.qInt q (2 * n + 1))) =
        Polynomial.C (QAnalogue.qInt q (2 * n + 1) * qShiftedStirlingFirstB q n k) *
          (Polynomial.X : A[X]) ^ k from fun k ↦ by rw [map_mul]; ring]
    rw [← add_zero (∑ k ∈ Finset.range (n + 1),
        Polynomial.C (QAnalogue.qInt q (2 * n + 1) * qShiftedStirlingFirstB q n k) *
          (Polynomial.X : A[X]) ^ k),
      ← show Polynomial.C (QAnalogue.qInt q (2 * n + 1) *
        qShiftedStirlingFirstB q n (n + 1)) * (Polynomial.X : A[X]) ^ (n + 1) = 0 by
        simp [qShiftedStirlingFirstB_eq_zero_of_lt q n.lt_succ_self],
      ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ (n + 1),
      Finset.sum_range_succ' _ (n + 1), qShiftedStirlingFirstB_succ_zero_rec]
    simp only [qShiftedStirlingFirstB_succ_succ, map_add, add_mul, Finset.sum_add_distrib]; abel

/-- Specialization at $q = 1$: $ss_1^B(n, k) = s^B(n, k)$ over any semiring `A`. -/
theorem qShiftedStirlingFirstB_one {A : Type*} [Semiring A] (n k : ℕ) :
    qShiftedStirlingFirstB (1 : A) n k = (typeBStirlingFirst n k : A) := by
  rw [qShiftedStirlingFirstB_def, ← card_typeBRGWordsFirst n k]; simp

/-- Specialization at $q = 1$ agrees with `Nat.stirlingFirstB`:
$ss_1^B(n, k) = c_B(n, k)$ over any semiring `A`. -/
theorem qShiftedStirlingFirstB_one_eq_stirlingFirstB {A : Type*} [Semiring A] (n k : ℕ) :
    qShiftedStirlingFirstB (1 : A) n k = (Nat.stirlingFirstB n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp [qShiftedStirlingFirstB_zero]
  | succ n ih => cases k with
    | zero => rw [qShiftedStirlingFirstB_succ_zero_rec, QAnalogue.qInt_one_left, ih 0,
        Nat.stirlingFirstB_succ_zero, Nat.cast_mul]
    | succ k => rw [qShiftedStirlingFirstB_succ_succ, ih k, ih (k + 1), QAnalogue.qInt_one_left,
        Nat.stirlingFirstB_succ_succ]; push_cast; rfl

end Papers.arxiv_2401_08365
