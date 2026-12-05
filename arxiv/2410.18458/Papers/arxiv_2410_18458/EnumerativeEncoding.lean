module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted
   run-lengths", arXiv:2410.18458 (v1), https://arxiv.org/abs/2410.18458v1, DOI:
   https://doi.org/10.1007/s40314-024-03055-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2410_18458.BalancedCodes
public import Papers.arxiv_2410_18458.CyclicRunLength
public import Papers.arxiv_2410_18458.RunLengthCodes
public import TauCeti.InformationTheory.Hamming

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generating Function of Cyclic Carlitz Words, Enumerative Encoding, and Hamming Additivity

Formalizes the ordinary generating function of cyclic Carlitz words from Section 2.1
(`\label{sec:preliminaries}`, L82–L85), enumerative encoding and zero-product reduction from
Section 6 (`\label{sec:encoding}`, L641–L669), and Hamming distance additivity from Section 7
(`\label{sec:discussion}`, L676) of Stanovnik, Moškon, and Mraz (`arXiv:2410.18458v1`), under
standard Lean axioms.

## Source correspondence

- Section 2.1 (L82–L85) — `cyclicCarlitzSeries`, `cyclicCarlitzSeries_mul_denom`.
- Section 6 (`\label{sec:encoding}`, L641–L669) — `fimmelLevelUnrank`, `fimmelLevelUnrank_spec`,
  `fimmelCodeUnrank`, `fimmelCompactUnrank`, `exists_fimmelPartition_zero_prod_gt_half`,
  `epsBalancedUnrank`, `epsBalancedUnrank_spec`, `rllCodeUnrank`, `rllBoundaryPowers`,
  `card_rllBoundaryPowers`, `rllBoundaryPowersUnrank`.
  Typographical/indexing normalizations in `fimmelLevelUnrank_spec` and `epsBalancedUnrank_spec`:
  printed displays mix 1-indexed `< k_1 ≤` with 0-indexed `⌊k_2 / |R|⌋`, `k_2 mod |R|`, omit
  Macaulay brackets on `⟨k + i - n⟩`, write `i` for outer `l`, and write `k + i - n` instead
  of `⟨r + l - n⟩`.
- Section 7 (`\label{sec:discussion}`, L676) — `wordHammingDist`,
  `wordHammingDist_eq_hammingDist`, `wordHammingDist_append`,
  `FimmelPartition.wordHammingDist_codeSplit`.
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Ordinary generating function of cyclic Carlitz words -/

/-- Ordinary generating function `F_q(z) = ∑_{n ≥ 2} |cyclicCarlitzWords α n| z^n` of cyclic
Carlitz words over a finite alphabet `α`. -/
noncomputable def cyclicCarlitzSeries (α : Type*) [Fintype α] [DecidableEq α] : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if 2 ≤ n then ((cyclicCarlitzWords α n).card : ℤ) else 0

lemma cyclicCarlitzSeries_def (α : Type*) [Fintype α] [DecidableEq α] :
    cyclicCarlitzSeries α =
      PowerSeries.mk fun n ↦ if 2 ≤ n then ((cyclicCarlitzWords α n).card : ℤ) else 0 := by
  rfl

@[simp, grind =] lemma coeff_cyclicCarlitzSeries (α : Type*) [Fintype α] [DecidableEq α]
    (n : ℕ) :
    PowerSeries.coeff n (cyclicCarlitzSeries α) =
      if 2 ≤ n then ((cyclicCarlitzWords α n).card : ℤ) else 0 := by
  rw [cyclicCarlitzSeries_def, PowerSeries.coeff_mk]

/-- Rational generating function identity `F_q(z) = q(q - 1) z^2 / ((z + 1)(1 - (q - 1)z))`
cleared of denominators for cyclic Carlitz words over a finite alphabet `α`. -/
theorem cyclicCarlitzSeries_mul_denom (α : Type*) [Fintype α] [DecidableEq α] :
    cyclicCarlitzSeries α *
        ((1 + PowerSeries.X) *
          (1 - PowerSeries.C ((Fintype.card α : ℤ) - 1) * PowerSeries.X)) =
      PowerSeries.C ((Fintype.card α : ℤ) * ((Fintype.card α : ℤ) - 1)) *
        PowerSeries.X ^ 2 := by
  let q : ℤ := Fintype.card α
  let F := cyclicCarlitzSeries α
  have hmul :
      F * ((1 + PowerSeries.X) * (1 - PowerSeries.C (q - 1) * PowerSeries.X)) =
        F - PowerSeries.C (q - 2) * (F * PowerSeries.X) -
          PowerSeries.C (q - 1) * (F * PowerSeries.X ^ 2) := by
    have hC : PowerSeries.C (q - 2) = PowerSeries.C (q - 1) - 1 := by
      rw [show q - 2 = (q - 1) - 1 by ring, map_sub, map_one]
    rw [hC]; ring
  rw [hmul]
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_sub (PowerSeries.coeff n), map_sub (PowerSeries.coeff n),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul_X_pow,
    PowerSeries.coeff_mul_X_pow', show F * PowerSeries.X = F * PowerSeries.X ^ 1 by rw [pow_one],
    PowerSeries.coeff_mul_X_pow']
  rcases n with _ | _ | _ | _ | k
  · simp [F]
  · simp [F]
  · simp only [show (1 : ℕ) ≤ 2 by decide, ↓reduceIte, le_rfl, tsub_self, F,
      coeff_cyclicCarlitzSeries, show ¬ (2 : ℕ) ≤ 1 by decide, show ¬ (2 : ℕ) ≤ 0 by decide]
    rw [card_cyclicCarlitzWords α (by decide : 2 ≤ 2)]; dsimp only [q]; ring
  · simp only [show (1 : ℕ) ≤ 3 by decide, ↓reduceIte, show (2 : ℕ) ≤ 3 by decide,
      show (2 : ℕ) ≤ 2 by decide, show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) - 1 = 2 by decide,
      show (3 : ℕ) - 2 = 1 by decide, F, coeff_cyclicCarlitzSeries, show ¬ (2 : ℕ) ≤ 1 by decide]
    rw [card_cyclicCarlitzWords α (by decide : 2 ≤ 3),
      card_cyclicCarlitzWords α (by decide : 2 ≤ 2)]
    dsimp only [q]; ring
  · simp only [show 1 ≤ k + 4 by omega, ↓reduceIte, show 2 ≤ k + 4 by omega,
      show k + 4 ≠ 2 by omega, show k + 4 - 1 = k + 3 by omega,
      show k + 4 - 2 = k + 2 by omega, show 2 ≤ k + 3 by omega, show 2 ≤ k + 2 by omega,
      F, coeff_cyclicCarlitzSeries]
    rw [card_cyclicCarlitzWords α (by omega : 2 ≤ k + 4),
      card_cyclicCarlitzWords α (by omega : 2 ≤ k + 3),
      card_cyclicCarlitzWords α (by omega : 2 ≤ k + 2)]
    dsimp only [q]
    rw [show k + 4 = (k + 2) + 2 by omega, show k + 3 = (k + 2) + 1 by omega, pow_add, pow_add]
    ring

/-! ### Cumulative-sum interval unranking infrastructure -/

private def finEquivIcc (a b : ℕ) : Fin (b + 1 - a) ≃ {x : ℕ // x ∈ Finset.Icc a b} where
  toFun t := ⟨a + t.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun x := ⟨x.1 - a, by have := Finset.mem_Icc.mp x.2; omega⟩
  left_inv t := Fin.ext (by simp)
  right_inv x := Subtype.ext (by have := (Finset.mem_Icc.mp x.2).1; dsimp only; omega)

private lemma sum_Icc_eq_sum_Ico_add (f : ℕ → ℕ) {a x : ℕ} (hax : a ≤ x) :
    ∑ y ∈ Finset.Icc a x, f y = ∑ y ∈ Finset.Ico a x, f y + f x := by
  have heq : Finset.Icc a x = insert x (Finset.Ico a x) := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [heq, Finset.sum_insert (by simp), add_comm]

private lemma sum_fin_eq_sum_Icc (a b : ℕ) (f : ℕ → ℕ) :
    (∑ t : Fin (b + 1 - a), f (a + t.1)) = ∑ x ∈ Finset.Icc a b, f x :=
  (Fintype.sum_equiv (finEquivIcc a b) (fun t ↦ f (a + t.1)) (fun x ↦ f x.1)
    fun _ ↦ rfl).trans (Finset.sum_attach (Finset.Icc a b) f)

private lemma sum_fin_prefix_eq_sum_Ico {a b : ℕ} (f : ℕ → ℕ) (t : Fin (b + 1 - a)) :
    (∑ s : Fin t.1, f (a + (Fin.castLE t.2.le s).1)) = ∑ y ∈ Finset.Ico a (a + t.1), f y :=
  Finset.sum_bij (fun s _ ↦ a + s.1) (fun _ _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun y hy ↦ by
      rw [Finset.mem_Ico] at hy
      exact ⟨⟨y - a, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

private def intervalSigmaUnrank (a b : ℕ) (f : ℕ → ℕ) (T : ℕ → Type*)
    (e : ∀ x ∈ Finset.Icc a b, Fin (f x) ≃ T x) :
    Fin (∑ x ∈ Finset.Icc a b, f x) ≃ (x : {x : ℕ // x ∈ Finset.Icc a b}) × T x.1 :=
  ((finCongr (sum_fin_eq_sum_Icc a b f).symm).trans finSigmaFinEquiv.symm).trans
    ((Equiv.sigmaCongrLeft (finEquivIcc a b)).trans (Equiv.sigmaCongrRight fun x ↦ e x.1 x.2))

private lemma intervalSigmaUnrank_symm_val {a b : ℕ} {f : ℕ → ℕ} {T : ℕ → Type*}
    (e : ∀ x ∈ Finset.Icc a b, Fin (f x) ≃ T x)
    {x : ℕ} (hx : x ∈ Finset.Icc a b) (v : T x) :
    ((intervalSigmaUnrank a b f T e).symm ⟨⟨x, hx⟩, v⟩).1 =
      ∑ y ∈ Finset.Ico a x, f y + ((e x hx).symm v).1 := by
  have haux : ∀ (t : Fin (b + 1 - a)) (ht : a + t.1 ∈ Finset.Icc a b) (w : T (a + t.1)),
      ((intervalSigmaUnrank a b f T e).symm ⟨⟨a + t.1, ht⟩, w⟩).1 =
        ∑ y ∈ Finset.Ico a (a + t.1), f y + ((e (a + t.1) ht).symm w).1 := by
    intro t ht w
    let p : (s : Fin (b + 1 - a)) × Fin (f (a + s.1)) := ⟨t, (e (a + t.1) ht).symm w⟩
    have hinv : intervalSigmaUnrank a b f T e
        (finCongr (sum_fin_eq_sum_Icc a b f) (finSigmaFinEquiv p)) = ⟨⟨a + t.1, ht⟩, w⟩ := by
      simp [intervalSigmaUnrank, finEquivIcc, p]
    rw [← hinv, Equiv.symm_apply_apply]
    change (finSigmaFinEquiv p).1 = _
    rw [finSigmaFinEquiv_apply, sum_fin_prefix_eq_sum_Ico]
  let t : Fin (b + 1 - a) := (finEquivIcc a b).symm ⟨x, hx⟩
  have hax : a + t.1 = x := by
    have := (Finset.mem_Icc.mp hx).1; change a + (x - a) = x; omega
  have ht_mem : a + t.1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let w : T (a + t.1) := cast (congrArg T hax.symm) v
  have hw_heq : HEq w v := cast_heq _ v
  have hshift : ∀ (y : ℕ) (hy : y ∈ Finset.Icc a b) (u : T y), y = x → HEq u v →
      ((intervalSigmaUnrank a b f T e).symm ⟨⟨y, hy⟩, u⟩).1 =
        ((intervalSigmaUnrank a b f T e).symm ⟨⟨x, hx⟩, v⟩).1 ∧
      ((e y hy).symm u).1 = ((e x hx).symm v).1 := by
    rintro y hy u rfl hu; cases eq_of_heq hu; exact ⟨rfl, rfl⟩
  obtain ⟨h1, h2⟩ := hshift (a + t.1) ht_mem w hax hw_heq
  rw [← h1, haux t ht_mem w, h2, hax]

private lemma intervalSigmaUnrank_fst_eq_iff {a b : ℕ} {f : ℕ → ℕ} {T : ℕ → Type*}
    (e : ∀ x ∈ Finset.Icc a b, Fin (f x) ≃ T x)
    (k : Fin (∑ x ∈ Finset.Icc a b, f x)) {x : ℕ} (hx : x ∈ Finset.Icc a b) :
    (intervalSigmaUnrank a b f T e k).1 = ⟨x, hx⟩ ↔
      ∑ y ∈ Finset.Ico a x, f y ≤ k.1 ∧ k.1 < ∑ y ∈ Finset.Icc a x, f y := by
  have hx_le : a ≤ x := (Finset.mem_Icc.mp hx).1
  set p := intervalSigmaUnrank a b f T e k
  have hk_eq : k.1 = ∑ y ∈ Finset.Ico a p.1.1, f y + ((e p.1.1 p.1.2).symm p.2).1 :=
    (congrArg Fin.val (Equiv.symm_apply_apply _ k).symm).trans
      (intervalSigmaUnrank_symm_val e p.1.2 p.2)
  have hp_lt : ((e p.1.1 p.1.2).symm p.2).1 < f p.1.1 := ((e p.1.1 p.1.2).symm p.2).2
  constructor
  · intro heq; have hzx : p.1.1 = x := congrArg Subtype.val heq
    have hsum : ∑ y ∈ Finset.Ico a x, f y = ∑ y ∈ Finset.Ico a p.1.1, f y := by rw [hzx]
    have hp_lt' : ((e p.1.1 p.1.2).symm p.2).1 < f x := by rwa [← hzx]
    rw [sum_Icc_eq_sum_Ico_add f hx_le]; omega
  · rintro ⟨hlo, hhi⟩; have hp_ge : a ≤ p.1.1 := (Finset.mem_Icc.mp p.1.2).1
    refine Subtype.ext ?_
    rcases lt_trichotomy p.1.1 x with hlt | heq | hgt
    · have hle := Finset.sum_le_sum_of_subset (f := f)
        (Finset.Icc_subset_Ico_right hlt : Finset.Icc a p.1.1 ⊆ Finset.Ico a x)
      rw [sum_Icc_eq_sum_Ico_add f hp_ge] at hle; omega
    · exact heq
    · have hle := Finset.sum_le_sum_of_subset (f := f)
        (Finset.Icc_subset_Ico_right hgt : Finset.Icc a x ⊆ Finset.Ico a p.1.1)
      omega

private lemma intervalSigmaUnrank_eq_of_bounds {a b : ℕ} {f : ℕ → ℕ} {T : ℕ → Type*}
    (e : ∀ x ∈ Finset.Icc a b, Fin (f x) ≃ T x)
    (k : Fin (∑ x ∈ Finset.Icc a b, f x)) {x : ℕ} (hx : x ∈ Finset.Icc a b)
    (hlo : ∑ y ∈ Finset.Ico a x, f y ≤ k.1) (hhi : k.1 < ∑ y ∈ Finset.Icc a x, f y) :
    intervalSigmaUnrank a b f T e k =
      ⟨⟨x, hx⟩, e x hx ⟨k.1 - ∑ y ∈ Finset.Ico a x, f y, by
        rw [sum_Icc_eq_sum_Ico_add f (Finset.mem_Icc.mp hx).1] at hhi; omega⟩⟩ := by
  refine (Equiv.eq_symm_apply _).mp (Fin.ext ?_)
  rw [intervalSigmaUnrank_symm_val, Equiv.symm_apply_apply]; dsimp only; omega

/-! ### Section 6: Fimmel level/code unranking and compact recursive unranker -/

section FimmelUnrank

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

private def findLevelSplit (P : FimmelPartition α n) (i : ℕ) (w : List α) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if w.take (m + 1) ∈ P.left (m + 1) ∧ w.drop (m + 1) ∈ P.right (i - (m + 1)) then m + 1
    else findLevelSplit P i w m

private lemma findLevelSplit_eq_of_split (P : FimmelPartition α n) {i j : ℕ}
    (hj : j ∈ Finset.Icc 1 (i - 1)) {u v : List α} (hu : u ∈ P.left j)
    (hv : v ∈ P.right (i - j)) :
    ∀ m : ℕ, j ≤ m → m ≤ i - 1 → findLevelSplit P i (u ++ v) m = j := by
  intro m hjm hmi; induction m with
  | zero => have := (Finset.mem_Icc.mp hj).1; omega
  | succ m ih =>
    rw [findLevelSplit]
    by_cases hm_eq : m + 1 = j
    · subst hm_eq; have hu_len : u.length = m + 1 := P.length_of_mem_left hu
      have ht : (u ++ v).take (m + 1) = u := by rw [← hu_len, List.take_left]
      have hd : (u ++ v).drop (m + 1) = v := by rw [← hu_len, List.drop_left]
      simp [ht, hd, hu, hv]
    · have hfalse : ¬ ((u ++ v).take (m + 1) ∈ P.left (m + 1) ∧
          (u ++ v).drop (m + 1) ∈ P.right (i - (m + 1))) := by
        rintro ⟨ht, hd⟩
        exact hm_eq (P.unique_levelSplit (Finset.mem_Icc.mpr ⟨by omega, hmi⟩) hj ht hd hu hv
          (List.take_append_drop (m + 1) (u ++ v))).1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]; exact ih (by omega) (by omega)

private lemma findLevelSplit_mem_spec (P : FimmelPartition α n) {i : ℕ} (a b : ℕ)
    (ha : 1 ≤ a) (hbi : b ≤ i - 1) {w : List α}
    (hw : ∃ j₀ ∈ Finset.Icc a b, w ∈ wordMul (P.left j₀) (P.right (i - j₀))) :
    let j := findLevelSplit P i w b
    j ∈ Finset.Icc a b ∧ w.take j ∈ P.left j ∧ w.drop j ∈ P.right (i - j) := by
  rcases hw with ⟨j₀, hj₀, hmul⟩
  rcases mem_wordMul.mp hmul with ⟨u, hu, v, hv, heq⟩
  have hjb := Finset.mem_Icc.mp hj₀
  have hj_eq : findLevelSplit P i w b = j₀ := by
    simpa [heq] using findLevelSplit_eq_of_split P (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      hu hv b hjb.2 hbi
  rw [hj_eq]; have hu_len : u.length = j₀ := P.length_of_mem_left hu
  exact ⟨hj₀, (by rw [← heq, ← hu_len, List.take_left] : w.take j₀ = u) ▸ hu,
    (by rw [← heq, ← hu_len, List.drop_left] : w.drop j₀ = v) ▸ hv⟩

private def levelSplitEquiv (P : FimmelPartition α n) (i : ℕ) :
    (j : {j : ℕ // j ∈ Finset.Icc 1 (i - 1)}) ×
        ({u : List α // u ∈ P.left j.1} × {v : List α // v ∈ P.right (i - j.1)}) ≃
      {w : List α // w ∈ P.levelUnion i} where
  toFun p := ⟨p.2.1.1 ++ p.2.2.1,
    P.mem_levelUnion_iff.mpr ⟨p.1.1, p.1.2, mem_wordMul.mpr ⟨_, p.2.1.2, _, p.2.2.2, rfl⟩⟩⟩
  invFun w :=
    let j := findLevelSplit P i w.1 (i - 1)
    have hspec : j ∈ Finset.Icc 1 (i - 1) ∧
        w.1.take j ∈ P.left j ∧ w.1.drop j ∈ P.right (i - j) :=
      findLevelSplit_mem_spec P 1 (i - 1) le_rfl le_rfl (P.mem_levelUnion_iff.mp w.2)
    ⟨⟨j, hspec.1⟩, ⟨⟨w.1.take j, hspec.2.1⟩, ⟨w.1.drop j, hspec.2.2⟩⟩⟩
  left_inv p := by
    rcases p with ⟨⟨j, hj⟩, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩⟩
    have hinj : ∀ {p₁ p₂ : (j : {j : ℕ // j ∈ Finset.Icc 1 (i - 1)}) ×
        ({u : List α // u ∈ P.left j.1} × {v : List α // v ∈ P.right (i - j.1)})},
        p₁.2.1.1 ++ p₁.2.2.1 = p₂.2.1.1 ++ p₂.2.2.1 → p₁ = p₂ := by
      intro ⟨⟨j₁, hj₁⟩, ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩⟩ ⟨⟨j₂, hj₂⟩, ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩⟩ heq
      rcases P.unique_levelSplit hj₁ hj₂ hu₁ hv₁ hu₂ hv₂ heq with ⟨rfl, rfl, rfl⟩; rfl
    exact hinj (List.take_append_drop _ (u ++ v))
  right_inv w := Subtype.ext (List.take_append_drop _ w.1)

private def fimmelLevelUnrankLT (P : FimmelPartition α n) (i : ℕ)
    (eL : ∀ l < i, Fin (P.left l).card ≃ {w // w ∈ P.left l})
    (eR : ∀ l < i, Fin (P.right l).card ≃ {w // w ∈ P.right l}) :
    Fin (P.levelUnion i).card ≃ {w // w ∈ P.levelUnion i} :=
  ((finCongr P.card_levelUnion).trans
    (intervalSigmaUnrank 1 (i - 1) (fun j ↦ (P.left j).card * (P.right (i - j)).card)
      (fun j ↦ {u // u ∈ P.left j} × {v // v ∈ P.right (i - j)})
      (fun j hj ↦ have hj_b := Finset.mem_Icc.mp hj
        finProdFinEquiv.symm.trans
          (Equiv.prodCongr (eL j (by omega)) (eR (i - j) (by omega)))))).trans
    (levelSplitEquiv P i)

end FimmelUnrank

/-- 0-indexed cumulative-sum unranking bijection
`Fin (P.levelUnion i).card ≃ {w // w ∈ P.levelUnion i}` for level `i` of a `FimmelPartition`,
given unrankers `eL`, `eR` on each `P.left l`, `P.right l`. -/
def fimmelLevelUnrank {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : FimmelPartition α n)
    (eL : ∀ l, Fin (P.left l).card ≃ {w // w ∈ P.left l})
    (eR : ∀ l, Fin (P.right l).card ≃ {w // w ∈ P.right l})
    (i : ℕ) : Fin (P.levelUnion i).card ≃ {w // w ∈ P.levelUnion i} :=
  fimmelLevelUnrankLT P i (fun l _ ↦ eL l) (fun l _ ↦ eR l)

/-- Exact 0-indexed cumulative-sum characterization of `fimmelLevelUnrank`: `k₁` lands in
`wordMul (P.left j) (P.right (i - j))` iff `∑_{l=1}^{j-1} |L_l| |R_{i-l}| ≤ k₁ < ∑_{l=1}^j ...`,
in which case it concatenates the `(k₂ / |R_{i-j}|)`-th element of `L_j` and the
`(k₂ % |R_{i-j}|)`-th element of `R_{i-j}`. -/
theorem fimmelLevelUnrank_spec {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : FimmelPartition α n)
    (eL : ∀ l, Fin (P.left l).card ≃ {w // w ∈ P.left l})
    (eR : ∀ l, Fin (P.right l).card ≃ {w // w ∈ P.right l})
    {i j : ℕ} (hj : j ∈ Finset.Icc 1 (i - 1))
    (k₁ : Fin (P.levelUnion i).card) :
    ((fimmelLevelUnrank P eL eR i k₁).1 ∈ wordMul (P.left j) (P.right (i - j)) ↔
      ∑ l ∈ Finset.Icc 1 (j - 1), (P.left l).card * (P.right (i - l)).card ≤ k₁.1 ∧
      k₁.1 < ∑ l ∈ Finset.Icc 1 j, (P.left l).card * (P.right (i - l)).card) ∧
    (∑ l ∈ Finset.Icc 1 (j - 1), (P.left l).card * (P.right (i - l)).card ≤ k₁.1 →
     k₁.1 < ∑ l ∈ Finset.Icc 1 j, (P.left l).card * (P.right (i - l)).card →
      let k₂ := k₁.1 - ∑ l ∈ Finset.Icc 1 (j - 1), (P.left l).card * (P.right (i - l)).card
      ∃ (hL : k₂ / (P.right (i - j)).card < (P.left j).card)
        (hR : k₂ % (P.right (i - j)).card < (P.right (i - j)).card),
        (fimmelLevelUnrank P eL eR i k₁).1 =
          (eL j ⟨k₂ / (P.right (i - j)).card, hL⟩).1 ++
          (eR (i - j) ⟨k₂ % (P.right (i - j)).card, hR⟩).1) := by
  have hj_b := Finset.mem_Icc.mp hj
  have hico_eq : Finset.Ico 1 j = Finset.Icc 1 (j - 1) := by
    ext l; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  let f : ℕ → ℕ := fun l ↦ (P.left l).card * (P.right (i - l)).card
  let T : ℕ → Type _ := fun l ↦ {u : List α // u ∈ P.left l} × {v : List α // v ∈ P.right (i - l)}
  let eBlock : ∀ l ∈ Finset.Icc 1 (i - 1), Fin (f l) ≃ T l := fun l _ ↦
    finProdFinEquiv.symm.trans (Equiv.prodCongr (eL l) (eR (i - l)))
  let kCast : Fin (∑ l ∈ Finset.Icc 1 (i - 1), f l) := finCongr P.card_levelUnion k₁
  let p := intervalSigmaUnrank 1 (i - 1) f T eBlock kCast
  have hp_eq : (fimmelLevelUnrank P eL eR i k₁).1 = p.2.1.1 ++ p.2.2.1 := rfl
  refine ⟨?_, ?_⟩
  · rw [show (fimmelLevelUnrank P eL eR i k₁).1 ∈ wordMul (P.left j) (P.right (i - j)) ↔
        p.1 = ⟨j, hj⟩ from by
      rw [hp_eq]; refine ⟨fun hmul ↦ ?_, fun hpeq ↦ ?_⟩
      · rcases mem_wordMul.mp hmul with ⟨u, hu, v, hv, heq⟩
        exact Subtype.ext (P.unique_levelSplit p.1.2 hj p.2.1.2 p.2.2.2 hu hv heq.symm).1
      · have hp1 : p.1.1 = j := congrArg Subtype.val hpeq
        exact mem_wordMul.mpr ⟨_, hp1 ▸ p.2.1.2, _, hp1 ▸ p.2.2.2, rfl⟩]
    rw [intervalSigmaUnrank_fst_eq_iff eBlock kCast hj, hico_eq]; rfl
  · intro hlo hhi
    have hlo' : ∑ l ∈ Finset.Ico 1 j, f l ≤ kCast.1 := by simpa [hico_eq, kCast] using hlo
    have hhi' : kCast.1 < ∑ l ∈ Finset.Icc 1 j, f l := by simpa [kCast] using hhi
    have hk₁_eq : kCast.1 = k₁.1 := rfl
    have hk₂_lt : k₁.1 - ∑ l ∈ Finset.Icc 1 (j - 1), f l < f j := by
      have hsum := sum_Icc_eq_sum_Ico_add f hj_b.1
      rw [hico_eq] at hsum hlo'; rw [hk₁_eq] at hlo' hhi'; omega
    have hR_pos : 0 < (P.right (i - j)).card := by
      by_contra hR0
      have hfz : f j = 0 := by simp [f, Nat.eq_zero_of_not_pos hR0]
      omega
    have hL : (k₁.1 - ∑ l ∈ Finset.Icc 1 (j - 1), f l) / (P.right (i - j)).card <
        (P.left j).card := by
      dsimp only [f] at hk₂_lt; exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hR : (k₁.1 - ∑ l ∈ Finset.Icc 1 (j - 1), f l) % (P.right (i - j)).card <
        (P.right (i - j)).card := Nat.mod_lt _ hR_pos
    refine ⟨hL, hR, ?_⟩
    have happ := intervalSigmaUnrank_eq_of_bounds eBlock kCast hj hlo' hhi'
    change p = _ at happ
    rw [hp_eq, happ]; dsimp only [eBlock, kCast]; simp only [Equiv.trans_apply, hico_eq]; rfl

private def codeEquivLevel {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : FimmelPartition α n) (e : Fin (P.levelUnion n).card ≃ {w // w ∈ P.levelUnion n}) :
    Fin P.code.card ≃ {w // w ∈ P.code} :=
  (finCongr (congrArg Finset.card P.code_def)).trans
    (e.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [P.code_def]))

/-- 0-indexed cumulative-sum unranking bijection `Fin P.code.card ≃ {w // w ∈ P.code}` for the
code generated by a `FimmelPartition`. -/
def fimmelCodeUnrank {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : FimmelPartition α n)
    (eL : ∀ l, Fin (P.left l).card ≃ {w // w ∈ P.left l})
    (eR : ∀ l, Fin (P.right l).card ≃ {w // w ∈ P.right l}) :
    Fin P.code.card ≃ {w // w ∈ P.code} :=
  codeEquivLevel P (fimmelLevelUnrank P eL eR n)

lemma fimmelCodeUnrank_def {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : FimmelPartition α n)
    (eL : ∀ l, Fin (P.left l).card ≃ {w // w ∈ P.left l})
    (eR : ∀ l, Fin (P.right l).card ≃ {w // w ∈ P.right l}) (k : Fin P.code.card) :
    (fimmelCodeUnrank P eL eR k).1 =
      (fimmelLevelUnrank P eL eR n (finCongr (congrArg Finset.card P.code_def) k)).1 := by
  rfl

private def fimmelCompactOrdersAux {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : FimmelPartition α n)
    (eL : ∀ i, (P.left i).card * (P.right i).card ≠ 0 →
      Fin (P.left i).card ≃ {w // w ∈ P.left i})
    (eR : ∀ i, (P.left i).card * (P.right i).card ≠ 0 →
      Fin (P.right i).card ≃ {w // w ∈ P.right i}) (i : ℕ) :
    (Fin (P.left i).card ≃ {w // w ∈ P.left i}) ×
      (Fin (P.right i).card ≃ {w // w ∈ P.right i}) :=
  if hprod : (P.left i).card * (P.right i).card ≠ 0 then (eL i hprod, eR i hprod)
  else if hi0 : i = 0 ∨ n ≤ i then
    have hem := P.outside_empty hi0
    have : IsEmpty {w // w ∈ P.left i} := by rw [hem.1]; exact inferInstance
    have : IsEmpty {w // w ∈ P.right i} := by rw [hem.2]; exact inferInstance
    have : IsEmpty (Fin (P.left i).card) := by rw [hem.1, Finset.card_empty]; exact Fin.isEmpty
    have : IsEmpty (Fin (P.right i).card) := by rw [hem.2, Finset.card_empty]; exact Fin.isEmpty
    (Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _)
  else if hi1 : i = 1 then
    False.elim (hi1 ▸ hprod <| Nat.mul_ne_zero (Finset.card_pos.mpr P.left_one_nonempty).ne'
      (Finset.card_pos.mpr P.right_one_nonempty).ne')
  else
    let eLevel := fimmelLevelUnrankLT P i
      (fun l _ ↦ (fimmelCompactOrdersAux P eL eR l).1)
      (fun l _ ↦ (fimmelCompactOrdersAux P eL eR l).2)
    if hR0 : (P.right i).card = 0 then
      have hRem : P.right i = ∅ := Finset.card_eq_zero.mp hR0
      have hLeq : P.left i = P.levelUnion i := by
        rw [P.levelUnion_def]; simpa [hRem] using P.union_step (i := i) (by omega) (by omega)
      have : IsEmpty {w // w ∈ P.right i} := by rw [hRem]; exact inferInstance
      have : IsEmpty (Fin (P.right i).card) := by rw [hR0]; exact Fin.isEmpty
      (((finCongr (congrArg Finset.card hLeq)).trans eLevel).trans
          (Equiv.subtypeEquivRight fun _ ↦ by rw [hLeq]), Equiv.equivOfIsEmpty _ _)
    else
      have hL0 : (P.left i).card = 0 :=
        (Nat.mul_eq_zero.mp (not_not.mp hprod)).resolve_right hR0
      have hLem : P.left i = ∅ := Finset.card_eq_zero.mp hL0
      have hReq : P.right i = P.levelUnion i := by
        rw [P.levelUnion_def]; simpa [hLem] using P.union_step (i := i) (by omega) (by omega)
      have : IsEmpty {w // w ∈ P.left i} := by rw [hLem]; exact inferInstance
      have : IsEmpty (Fin (P.left i).card) := by rw [hL0]; exact Fin.isEmpty
      (Equiv.equivOfIsEmpty _ _,
        ((finCongr (congrArg Finset.card hReq)).trans eLevel).trans
          (Equiv.subtypeEquivRight fun _ ↦ by rw [hReq]))
  termination_by i

/-- Recursive storage-skipping unranking bijection `Fin P.code.card ≃ {w // w ∈ P.code}` taking
orderings only on levels `i` where `(P.left i).card * (P.right i).card ≠ 0`, and reconstructing
any empty-complement level `P.left i` or `P.right i` recursively from `P.levelUnion i`. -/
def fimmelCompactUnrank {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : FimmelPartition α n)
    (eL : ∀ i, (P.left i).card * (P.right i).card ≠ 0 →
      Fin (P.left i).card ≃ {w // w ∈ P.left i})
    (eR : ∀ i, (P.left i).card * (P.right i).card ≠ 0 →
      Fin (P.right i).card ≃ {w // w ∈ P.right i}) :
    Fin P.code.card ≃ {w // w ∈ P.code} :=
  codeEquivLevel P (fimmelLevelUnrank P
    (fun i ↦ (fimmelCompactOrdersAux P eL eR i).1)
    (fun i ↦ (fimmelCompactOrdersAux P eL eR i).2) n)

/-! ### Section 6: Zero-product optimization for levels `i > n / 2` -/

section ZeroProd

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

private def rebuildPair (Q : FimmelPartition α n) (k : ℕ) (goLeft : Bool)
    (chooseLeft : ℕ → Bool) : ℕ → Finset (List α) × Finset (List α)
  | m =>
    if _hm0 : m = 0 ∨ n ≤ m then (∅, ∅)
    else if _hm_lt : m < k then (Q.left m, Q.right m)
    else
      let U : Finset (List α) := (Finset.Icc 1 (m - 1)).biUnion fun j ↦
        wordMul (if _hj : j < m then (rebuildPair Q k goLeft chooseLeft j).1 else ∅)
          (if _hj : m - j < m then (rebuildPair Q k goLeft chooseLeft (m - j)).2 else ∅)
      if (if m = k then goLeft else chooseLeft m) then (U, ∅) else (∅, U)
  termination_by m => m

private lemma rebuildPair_outside (Q : FimmelPartition α n) (k : ℕ) (goLeft : Bool)
    (chooseLeft : ℕ → Bool) {m : ℕ} (hm0 : m = 0 ∨ n ≤ m) :
    rebuildPair Q k goLeft chooseLeft m = (∅, ∅) := by rw [rebuildPair]; simp [hm0]

private lemma rebuildPair_lt (Q : FimmelPartition α n) (k : ℕ) (goLeft : Bool)
    (chooseLeft : ℕ → Bool) {m : ℕ} (hm_lt : m < k) :
    rebuildPair Q k goLeft chooseLeft m = (Q.left m, Q.right m) := by
  by_cases hm0 : m = 0 ∨ n ≤ m
  · obtain ⟨hL, hR⟩ := Q.outside_empty hm0; rw [rebuildPair_outside _ _ _ _ hm0, hL, hR]
  · rw [rebuildPair]; simp [hm0, hm_lt]

private lemma rebuildPair_ge (Q : FimmelPartition α n) (k : ℕ) (goLeft : Bool)
    (chooseLeft : ℕ → Bool) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (hkm : k ≤ m) :
    let U := (Finset.Icc 1 (m - 1)).biUnion fun j ↦
      wordMul (rebuildPair Q k goLeft chooseLeft j).1
        (rebuildPair Q k goLeft chooseLeft (m - j)).2
    rebuildPair Q k goLeft chooseLeft m =
      if (if m = k then goLeft else chooseLeft m) then (U, ∅) else (∅, U) := by
  have hm0 : ¬ (m = 0 ∨ n ≤ m) := by omega
  have hmlt : ¬ (m < k) := by omega
  dsimp only; conv_lhs => rw [rebuildPair]
  simp only [hm0, hmlt, ↓reduceDIte]
  have hU :
      ((Finset.Icc 1 (m - 1)).biUnion fun j ↦
        wordMul (if _hj : j < m then (rebuildPair Q k goLeft chooseLeft j).1 else ∅)
          (if _hj : m - j < m then (rebuildPair Q k goLeft chooseLeft (m - j)).2 else ∅)) =
      (Finset.Icc 1 (m - 1)).biUnion fun j ↦
        wordMul (rebuildPair Q k goLeft chooseLeft j).1
          (rebuildPair Q k goLeft chooseLeft (m - j)).2 :=
    Finset.biUnion_congr rfl fun j hj ↦ by
      have hjb := Finset.mem_Icc.mp hj; simp [show j < m by omega, show m - j < m by omega]
  rw [hU]

private def rebuildPartition (Q : FimmelPartition α n) (k : ℕ) (hk2 : 2 ≤ k)
    (goLeft : Bool) (chooseLeft : ℕ → Bool) : FimmelPartition α n where
  left m := (rebuildPair Q k goLeft chooseLeft m).1
  right m := (rebuildPair Q k goLeft chooseLeft m).2
  left_one_nonempty := by
    rw [rebuildPair_lt Q k goLeft chooseLeft (by omega)]; exact Q.left_one_nonempty
  right_one_nonempty := by
    rw [rebuildPair_lt Q k goLeft chooseLeft (by omega)]; exact Q.right_one_nonempty
  disjoint_one := by rw [rebuildPair_lt Q k goLeft chooseLeft (by omega)]; exact Q.disjoint_one
  union_one := by rw [rebuildPair_lt Q k goLeft chooseLeft (by omega)]; exact Q.union_one
  disjoint_step {i} hi2 hin := by
    by_cases hik : i < k
    · rw [rebuildPair_lt Q k goLeft chooseLeft hik]; exact Q.disjoint_step hi2 hin
    · rw [rebuildPair_ge Q k goLeft chooseLeft (by omega) hin (by omega)]; split_ifs <;> simp
  union_step {i} hi2 hin := by
    by_cases hik : i < k
    · rw [rebuildPair_lt Q k goLeft chooseLeft hik, Q.union_step hi2 hin]
      refine Finset.biUnion_congr rfl fun j hj ↦ ?_
      have hjb := Finset.mem_Icc.mp hj
      rw [rebuildPair_lt Q k goLeft chooseLeft (by omega),
        rebuildPair_lt Q k goLeft chooseLeft (by omega)]
    · rw [rebuildPair_ge Q k goLeft chooseLeft (by omega) hin (by omega)]; split_ifs <;> simp
  outside_empty {i} hi0 := by rw [rebuildPair_outside Q k goLeft chooseLeft hi0]; exact ⟨rfl, rfl⟩

private def levelLinearCoeffs (Q : FimmelPartition α n) (k : ℕ) (chooseLeft : ℕ → Bool) :
    ℕ → ℕ × ℕ × ℕ
  | m =>
    if _hm : k < m ∧ m ≤ n then
      (Finset.Icc 1 (m - 1)).sum fun j ↦
        if j < k ∧ m - j < k then ((Q.left j).card * (Q.right (m - j)).card, 0, 0)
        else if j = k then (0, (Q.right (m - k)).card, 0)
        else if m - j = k then (0, 0, (Q.left (m - k)).card)
        else if _hkj : k < j ∧ j < m then
          if chooseLeft j then
            let c := levelLinearCoeffs Q k chooseLeft j; let w := (Q.right (m - j)).card
            (w * c.1, w * c.2.1, w * c.2.2)
          else (0, 0, 0)
        else if _hkmj : k < m - j ∧ m - j < m then
          if !(chooseLeft (m - j)) then
            let c := levelLinearCoeffs Q k chooseLeft (m - j); let w := (Q.left j).card
            (w * c.1, w * c.2.1, w * c.2.2)
          else (0, 0, 0)
        else (0, 0, 0)
    else (0, 0, 0)
  termination_by m => m

private lemma levelUnion_card_eq_linear (Q : FimmelPartition α n) {k : ℕ}
    (hk_half : n / 2 < k) (chooseLeft : ℕ → Bool) (F : FimmelPartition α n)
    (hagree : ∀ i < k, F.left i = Q.left i ∧ F.right i = Q.right i)
    (hside : ∀ i, k < i → i < n → if chooseLeft i then F.right i = ∅ else F.left i = ∅) :
    ∀ m : ℕ, k < m → m ≤ n →
      (F.levelUnion m).card =
        (levelLinearCoeffs Q k chooseLeft m).1 +
          (levelLinearCoeffs Q k chooseLeft m).2.1 * (F.left k).card +
          (levelLinearCoeffs Q k chooseLeft m).2.2 * (F.right k).card := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hkm hmn
    have hm1 : 1 ≤ m := by omega
    have h2k : m < 2 * k := by omega
    have hsum_proj : ∀ (s : Finset ℕ) (g : ℕ → ℕ × ℕ × ℕ),
        (s.sum g).1 + (s.sum g).2.1 * (F.left k).card + (s.sum g).2.2 * (F.right k).card =
          s.sum fun j ↦ (g j).1 + (g j).2.1 * (F.left k).card +
            (g j).2.2 * (F.right k).card := fun s g ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha]; simp; linarith
    conv_rhs =>
      rw [levelLinearCoeffs]; simp only [hkm, hmn, and_self, ↓reduceDIte]
    rw [F.card_levelUnion, hsum_proj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjb := Finset.mem_Icc.mp hj
    split_ifs with h1 h2 h3 h4 hc h5 hc'
    · rw [(hagree j h1.1).1, (hagree (m - j) h1.2).2]; dsimp only; ring
    · subst h2; rw [(hagree (m - j) (by omega)).2]; dsimp only; ring
    · have hjm : j = m - k := by omega
      have hmk : m - (m - k) = k := by omega
      rw [hjm, (hagree (m - k) (by omega)).1, hmk]; dsimp only; ring
    · have hsj := hside j h4.1 (by omega); simp only [hc, ↓reduceIte] at hsj
      have hFj : F.left j = F.levelUnion j := by
        rw [F.levelUnion_def]; simpa [hsj] using F.union_step (i := j) (by omega) (by omega)
      rw [(hagree (m - j) (by omega)).2, hFj, ih j (by omega) h4.1 (by omega)]
      dsimp only; ring
    · have hsj := hside j h4.1 (by omega); simp [hc] at hsj; simp [hsj]
    · have hsmj := hside (m - j) h5.1 (by omega)
      have hc0 : chooseLeft (m - j) = false := by revert hc'; cases chooseLeft (m - j) <;> simp
      simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hsmj
      have hFmj : F.right (m - j) = F.levelUnion (m - j) := by
        rw [F.levelUnion_def]
        simpa [hsmj] using F.union_step (i := m - j) (by omega) (by omega)
      rw [(hagree j (by omega)).1, hFmj, ih (m - j) (by omega) h5.1 (by omega)]
      dsimp only; ring
    · have hsmj := hside (m - j) h5.1 (by omega)
      have hc1 : chooseLeft (m - j) = true := by revert hc'; cases chooseLeft (m - j) <;> simp
      simp [hc1] at hsmj; simp [hsmj]
    · omega

private lemma zero_prod_step_down (Q : FimmelPartition α n) {k : ℕ}
    (hk_half : n / 2 < k) (hkn : k < n)
    (hzero : ∀ i, k + 1 ≤ i → (Q.left i).card * (Q.right i).card = 0) :
    ∃ Q' : FimmelPartition α n,
      (∀ i < k, Q'.left i = Q.left i ∧ Q'.right i = Q.right i) ∧
      (∀ i, k ≤ i → (Q'.left i).card * (Q'.right i).card = 0) ∧
      Q.code.card ≤ Q'.code.card := by
  have hk2 : 2 ≤ k := by omega
  let chooseLeft : ℕ → Bool := fun m ↦ decide (Q.right m = ∅)
  let QL := rebuildPartition Q k hk2 true chooseLeft
  let QR := rebuildPartition Q k hk2 false chooseLeft
  have hagree_rb : ∀ (g : Bool) (i : ℕ), i < k →
      (rebuildPartition Q k hk2 g chooseLeft).left i = Q.left i ∧
        (rebuildPartition Q k hk2 g chooseLeft).right i = Q.right i := fun g i hi ↦ by
    change (rebuildPair Q k g chooseLeft i).1 = _ ∧ (rebuildPair Q k g chooseLeft i).2 = _
    rw [rebuildPair_lt Q k g chooseLeft hi]; exact ⟨rfl, rfl⟩
  have hsideQ : ∀ i, k < i → i < n → if chooseLeft i then Q.right i = ∅ else Q.left i = ∅ := by
    intro i hki _; have hz := hzero i (by omega); dsimp only [chooseLeft]
    by_cases hR : Q.right i = ∅
    · simp [hR]
    · simp only [hR, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Finset.card_eq_zero.mp ((Nat.mul_eq_zero.mp hz).resolve_right
        (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hR)))
  have hside_rb : ∀ (g : Bool) (i : ℕ), k < i → i < n →
      if chooseLeft i then (rebuildPartition Q k hk2 g chooseLeft).right i = ∅
      else (rebuildPartition Q k hk2 g chooseLeft).left i = ∅ := fun g i hki hin ↦ by
    change if chooseLeft i then (rebuildPair Q k g chooseLeft i).2 = ∅
      else (rebuildPair Q k g chooseLeft i).1 = ∅
    rw [rebuildPair_ge Q k g chooseLeft (by omega) hin (by omega)]
    simp only [show i ≠ k by omega, ↓reduceIte]; cases chooseLeft i <;> simp
  have hlinQ := levelUnion_card_eq_linear Q hk_half chooseLeft Q (fun _ _ ↦ ⟨rfl, rfl⟩)
    hsideQ n hkn le_rfl
  have hlin_rb : ∀ g, (rebuildPartition Q k hk2 g chooseLeft).code.card =
      (levelLinearCoeffs Q k chooseLeft n).1 +
        (levelLinearCoeffs Q k chooseLeft n).2.1 *
          ((rebuildPartition Q k hk2 g chooseLeft).left k).card +
        (levelLinearCoeffs Q k chooseLeft n).2.2 *
          ((rebuildPartition Q k hk2 g chooseLeft).right k).card := fun g ↦ by
    rw [FimmelPartition.code_def]
    exact levelUnion_card_eq_linear Q hk_half chooseLeft _ (hagree_rb g) (hside_rb g) n hkn le_rfl
  rw [← Q.code_def] at hlinQ
  have hU_Q : (Q.left k).card + (Q.right k).card = (Q.levelUnion k).card := by
    rw [← Finset.card_union_of_disjoint (Q.disjoint_step hk2 hkn), Q.union_step hk2 hkn,
      ← Q.levelUnion_def]
  have hU_eq : ∀ g, ((Finset.Icc 1 (k - 1)).biUnion fun j ↦
      wordMul (rebuildPair Q k g chooseLeft j).1
        (rebuildPair Q k g chooseLeft (k - j)).2) = Q.levelUnion k := fun g ↦ by
    rw [Q.levelUnion_def]; refine Finset.biUnion_congr rfl fun j hj ↦ ?_
    have hjb := Finset.mem_Icc.mp hj
    rw [rebuildPair_lt Q k g chooseLeft (by omega), rebuildPair_lt Q k g chooseLeft (by omega)]
  have hQL_k : QL.left k = Q.levelUnion k ∧ QL.right k = ∅ := by
    change (rebuildPair Q k true chooseLeft k).1 = _ ∧ (rebuildPair Q k true chooseLeft k).2 = _
    rw [rebuildPair_ge Q k true chooseLeft (by omega) hkn le_rfl]; simp [hU_eq true]
  have hQR_k : QR.left k = ∅ ∧ QR.right k = Q.levelUnion k := by
    change (rebuildPair Q k false chooseLeft k).1 = _ ∧ (rebuildPair Q k false chooseLeft k).2 = _
    rw [rebuildPair_ge Q k false chooseLeft (by omega) hkn le_rfl]; simp [hU_eq false]
  have hzero_rb : ∀ (g : Bool) (i : ℕ), k ≤ i →
      ((rebuildPartition Q k hk2 g chooseLeft).left i).card *
        ((rebuildPartition Q k hk2 g chooseLeft).right i).card = 0 := fun g i hki ↦ by
    by_cases hin : n ≤ i
    · have hem := (rebuildPartition Q k hk2 g chooseLeft).outside_empty (Or.inr hin)
      simp [hem.1, hem.2]
    · change (rebuildPair Q k g chooseLeft i).1.card *
        (rebuildPair Q k g chooseLeft i).2.card = 0
      rw [rebuildPair_ge Q k g chooseLeft (by omega) (by omega) hki]; split_ifs <;> simp
  set c := levelLinearCoeffs Q k chooseLeft n
  by_cases hcmp : c.2.1 ≤ c.2.2
  · refine ⟨QR, hagree_rb false, hzero_rb false, ?_⟩
    have hlinR : QR.code.card = c.1 + c.2.1 * (QR.left k).card + c.2.2 * (QR.right k).card :=
      hlin_rb false
    rw [hQR_k.1, hQR_k.2, Finset.card_empty, mul_zero, add_zero] at hlinR
    have h1 := Nat.mul_le_mul_right (Q.left k).card hcmp
    have h2 : c.2.2 * (Q.left k).card + c.2.2 * (Q.right k).card =
        c.2.2 * (Q.levelUnion k).card := by rw [← mul_add, hU_Q]
    omega
  · refine ⟨QL, hagree_rb true, hzero_rb true, ?_⟩
    have hlinL : QL.code.card = c.1 + c.2.1 * (QL.left k).card + c.2.2 * (QL.right k).card :=
      hlin_rb true
    rw [hQL_k.1, hQL_k.2, Finset.card_empty, mul_zero, add_zero] at hlinL
    have h1 := Nat.mul_le_mul_right (Q.right k).card (Nat.le_of_not_ge hcmp)
    have h2 : c.2.1 * (Q.left k).card + c.2.1 * (Q.right k).card =
        c.2.1 * (Q.levelUnion k).card := by rw [← mul_add, hU_Q]
    omega

end ZeroProd

/-- Given any `P : FimmelPartition α n`, there exists `Q : FimmelPartition α n` agreeing with `P`
on all levels `i ≤ n / 2`, having zero product `(Q.left i).card * (Q.right i).card = 0` for every
`i > n / 2`, and satisfying `P.code.card ≤ Q.code.card`. -/
theorem exists_fimmelPartition_zero_prod_gt_half {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (P : FimmelPartition α n) :
    ∃ Q : FimmelPartition α n,
      (∀ i ≤ n / 2, Q.left i = P.left i ∧ Q.right i = P.right i) ∧
      (∀ i, n / 2 < i → (Q.left i).card * (Q.right i).card = 0) ∧
      P.code.card ≤ Q.code.card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨P, fun _ _ ↦ ⟨rfl, rfl⟩, fun i hi ↦ ?_, le_rfl⟩
    have hem := P.outside_empty (i := i) (Or.inr (by omega)); simp [hem.1, hem.2]
  · have hstep : ∀ d : ℕ, n / 2 < n - d →
        ∃ Q : FimmelPartition α n,
          (∀ i < n - d, Q.left i = P.left i ∧ Q.right i = P.right i) ∧
          (∀ i, n - d ≤ i → (Q.left i).card * (Q.right i).card = 0) ∧
          P.code.card ≤ Q.code.card := by
      intro d; induction d with
      | zero =>
        intro _; refine ⟨P, fun _ _ ↦ ⟨rfl, rfl⟩, fun i hi ↦ ?_, le_rfl⟩
        have hem := P.outside_empty (i := i) (Or.inr (by omega)); simp [hem.1, hem.2]
      | succ d ih =>
        intro hk_half; obtain ⟨Q, hQa, hQz, hQc⟩ := ih (by omega)
        obtain ⟨Q', hQ'a, hQ'z, hQ'c⟩ :=
          zero_prod_step_down Q hk_half (by omega) (fun i hi ↦ hQz i (by omega))
        exact ⟨Q', fun i hi ↦ ⟨(hQ'a i hi).1.trans (hQa i (by omega)).1,
          (hQ'a i hi).2.trans (hQa i (by omega)).2⟩, hQ'z, hQc.trans hQ'c⟩
    obtain ⟨Q, hQa, hQz, hQc⟩ := hstep (n - (n / 2 + 1)) (by omega)
    rw [show n - (n - (n / 2 + 1)) = n / 2 + 1 by omega] at hQa hQz
    exact ⟨Q, fun i hi ↦ hQa i (by omega), fun i hi ↦ hQz i (by omega), hQc⟩

/-! ### Section 6: 3-level `ε`-balanced unranking -/

private def findBalSplit {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : FimmelPartition α n) (posSet : Finset α) (ε : ℝ) (w : List α)
    (hw : w ∈ P.epsBalancedCode posSet ε) :
    (i : {i : ℕ // i ∈ Finset.Icc 1 (n - 1)}) ×
      ((k : {k : ℕ // k ∈ Finset.Icc (epsMinPos n ε) (epsMaxPos n ε)}) ×
        ((j : {j : ℕ // j ∈ Finset.Icc (macaulayRamp ((k.1 : ℤ) + i.1 - n)) (min i.1 k.1)}) ×
          ({u : List α // u ∈ P.leftBal posSet i.1 j.1} ×
            {v : List α // v ∈ P.rightBal posSet (n - i.1) (k.1 - j.1)}))) :=
  let i := findLevelSplit P n w (n - 1)
  have hcode : w ∈ P.code ∧ IsEpsBalanced posSet ε w := by
    rwa [P.epsBalancedCode_eq_filter, Finset.mem_filter] at hw
  have hi_spec : i ∈ Finset.Icc 1 (n - 1) ∧ w.take i ∈ P.left i ∧ w.drop i ∈ P.right (n - i) :=
    findLevelSplit_mem_spec P 1 (n - 1) le_rfl le_rfl (P.mem_code_iff.mp hcode.1)
  have hi_b := Finset.mem_Icc.mp hi_spec.1
  have hsum : posCount posSet (w.take i) + posCount posSet (w.drop i) = posCount posSet w := by
    rw [← posCount_append, List.take_append_drop]
  have hk_mem : posCount posSet w ∈ Finset.Icc (epsMinPos n ε) (epsMaxPos n ε) := by
    have hbal := hcode.2; rw [isEpsBalanced_def, P.length_of_mem_code hcode.1] at hbal
    exact Finset.mem_Icc.mpr hbal
  have hu_le : posCount posSet (w.take i) ≤ i :=
    (posCount_le_length posSet (w.take i)).trans_eq (P.length_of_mem_left hi_spec.2.1)
  have hv_le : posCount posSet (w.drop i) ≤ n - i :=
    (posCount_le_length posSet (w.drop i)).trans_eq (P.length_of_mem_right hi_spec.2.2)
  have hj_mem : posCount posSet (w.take i) ∈
      Finset.Icc (macaulayRamp ((posCount posSet w : ℤ) + i - n))
        (min i (posCount posSet w)) := by
    rw [Finset.mem_Icc, macaulayRamp_def]; exact ⟨by omega, le_min hu_le (by omega)⟩
  have hdiff : posCount posSet (w.drop i) = posCount posSet w - posCount posSet (w.take i) := by
    omega
  ⟨⟨i, hi_spec.1⟩, ⟨⟨posCount posSet w, hk_mem⟩, ⟨⟨posCount posSet (w.take i), hj_mem⟩,
    ⟨w.take i, P.mem_leftBal_iff.mpr ⟨hi_spec.2.1, rfl⟩⟩,
    ⟨w.drop i, P.mem_rightBal_iff.mpr ⟨hi_spec.2.2, hdiff⟩⟩⟩⟩⟩

private def epsBalancedSigmaEquiv {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : FimmelPartition α n) (posSet : Finset α) (ε : ℝ) :
    (i : {i : ℕ // i ∈ Finset.Icc 1 (n - 1)}) ×
        ((k : {k : ℕ // k ∈ Finset.Icc (epsMinPos n ε) (epsMaxPos n ε)}) ×
          ((j : {j : ℕ // j ∈ Finset.Icc (macaulayRamp ((k.1 : ℤ) + i.1 - n)) (min i.1 k.1)}) ×
            ({u : List α // u ∈ P.leftBal posSet i.1 j.1} ×
              {v : List α // v ∈ P.rightBal posSet (n - i.1) (k.1 - j.1)}))) ≃
      {w : List α // w ∈ P.epsBalancedCode posSet ε} where
  toFun p := ⟨p.2.2.2.1.1 ++ p.2.2.2.2.1, by
    rw [P.epsBalancedCode_def]
    exact Finset.mem_biUnion.mpr ⟨p.1.1, p.1.2, Finset.mem_biUnion.mpr ⟨p.2.1.1, p.2.1.2,
      Finset.mem_biUnion.mpr ⟨p.2.2.1.1, p.2.2.1.2, mem_wordMul.mpr
        ⟨_, p.2.2.2.1.2, _, p.2.2.2.2.2, rfl⟩⟩⟩⟩⟩
  invFun w := findBalSplit P posSet ε w.1 w.2
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨k, hk⟩, ⟨j, hj⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩
    have hinj : ∀ {p₁ p₂ : (i : {i : ℕ // i ∈ Finset.Icc 1 (n - 1)}) ×
        ((k : {k : ℕ // k ∈ Finset.Icc (epsMinPos n ε) (epsMaxPos n ε)}) ×
          ((j : {j : ℕ // j ∈ Finset.Icc (macaulayRamp ((k.1 : ℤ) + i.1 - n)) (min i.1 k.1)}) ×
            ({u : List α // u ∈ P.leftBal posSet i.1 j.1} ×
              {v : List α // v ∈ P.rightBal posSet (n - i.1) (k.1 - j.1)})))},
        p₁.2.2.2.1.1 ++ p₁.2.2.2.2.1 = p₂.2.2.2.1.1 ++ p₂.2.2.2.2.1 → p₁ = p₂ := by
      intro ⟨⟨i₁, hi₁⟩, ⟨k₁, hk₁⟩, ⟨j₁, hj₁⟩, ⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩
            ⟨⟨i₂, hi₂⟩, ⟨k₂, hk₂⟩, ⟨j₂, hj₂⟩, ⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ heq
      rcases P.unique_levelSplit hi₁ hi₂
        (P.leftBal_subset_left _ _ _ hu₁) (P.rightBal_subset_right _ _ _ hv₁)
        (P.leftBal_subset_left _ _ _ hu₂) (P.rightBal_subset_right _ _ _ hv₂) heq with
        ⟨rfl, rfl, rfl⟩
      have hj_eq : j₁ = j₂ := (P.mem_leftBal_iff.mp hu₁).2.symm.trans (P.mem_leftBal_iff.mp hu₂).2
      have hjm₁ : j₁ ≤ k₁ := le_trans (Finset.mem_Icc.mp hj₁).2 (min_le_right _ _)
      have hjm₂ : j₂ ≤ k₂ := le_trans (Finset.mem_Icc.mp hj₂).2 (min_le_right _ _)
      subst hj_eq
      have hdiff : k₁ - j₁ = k₂ - j₁ :=
        (P.mem_rightBal_iff.mp hv₁).2.symm.trans (P.mem_rightBal_iff.mp hv₂).2
      have hk_eq : k₁ = k₂ := by omega
      subst hk_eq; rfl
    exact hinj (List.take_append_drop _ (u ++ v))
  right_inv w := Subtype.ext (List.take_append_drop _ w.1)

/-- 3-level 0-indexed cumulative-sum unranking bijection
`Fin (P.epsBalancedCode posSet ε).card ≃ {w // w ∈ P.epsBalancedCode posSet ε}` given unrankers
`eL`, `eR` on the positive-count blocks `P.leftBal` and `P.rightBal`. -/
noncomputable def epsBalancedUnrank {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : FimmelPartition α n) (posSet : Finset α) (ε : ℝ)
    (eL : ∀ i j, Fin (P.leftBal posSet i j).card ≃ {w // w ∈ P.leftBal posSet i j})
    (eR : ∀ i j, Fin (P.rightBal posSet i j).card ≃ {w // w ∈ P.rightBal posSet i j}) :
    Fin (P.epsBalancedCode posSet ε).card ≃ {w // w ∈ P.epsBalancedCode posSet ε} :=
  let kMin := epsMinPos n ε; let kMax := epsMaxPos n ε
  let jMin (i k : ℕ) := macaulayRamp ((k : ℤ) + i - n)
  let blockCard (i k j : ℕ) :=
    (P.leftBal posSet i j).card * (P.rightBal posSet (n - i) (k - j)).card
  let f₂ (i k : ℕ) := ∑ j ∈ Finset.Icc (jMin i k) (min i k), blockCard i k j
  let f₁ (i : ℕ) := ∑ k ∈ Finset.Icc kMin kMax, f₂ i k
  ((finCongr (P.card_epsBalancedCode_repaired posSet ε)).trans
    (intervalSigmaUnrank 1 (n - 1) f₁
      (fun i ↦ (k : {k : ℕ // k ∈ Finset.Icc kMin kMax}) ×
        ((j : {j : ℕ // j ∈ Finset.Icc (jMin i k.1) (min i k.1)}) ×
          ({u : List α // u ∈ P.leftBal posSet i j.1} ×
            {v : List α // v ∈ P.rightBal posSet (n - i) (k.1 - j.1)})))
      fun i _ ↦ intervalSigmaUnrank kMin kMax (f₂ i)
        (fun k ↦ (j : {j : ℕ // j ∈ Finset.Icc (jMin i k) (min i k)}) ×
          ({u : List α // u ∈ P.leftBal posSet i j.1} ×
            {v : List α // v ∈ P.rightBal posSet (n - i) (k - j.1)}))
        fun k _ ↦ intervalSigmaUnrank (jMin i k) (min i k) (blockCard i k)
          (fun j ↦ {u : List α // u ∈ P.leftBal posSet i j} ×
            {v : List α // v ∈ P.rightBal posSet (n - i) (k - j)})
          fun j _ ↦
            finProdFinEquiv.symm.trans (Equiv.prodCongr (eL i j) (eR (n - i) (k - j)))))
    |>.trans (epsBalancedSigmaEquiv P posSet ε)

/-- Exact 0-indexed 3-level cumulative-sum characterization of `epsBalancedUnrank`, pairing
`l ∈ [1, n - 1]`, `r ∈ [epsMinPos n ε, epsMaxPos n ε]`, and
`m ∈ [macaulayRamp ((r : ℤ) + l - n), min l r]` via `Finset.Ico` prefix sums. -/
theorem epsBalancedUnrank_spec {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : FimmelPartition α n) (posSet : Finset α) (ε : ℝ)
    (eL : ∀ i j, Fin (P.leftBal posSet i j).card ≃ {w // w ∈ P.leftBal posSet i j})
    (eR : ∀ i j, Fin (P.rightBal posSet i j).card ≃ {w // w ∈ P.rightBal posSet i j})
    {l r m : ℕ}
    (hl : l ∈ Finset.Icc 1 (n - 1))
    (hr : r ∈ Finset.Icc (epsMinPos n ε) (epsMaxPos n ε))
    (hm : m ∈ Finset.Icc (macaulayRamp ((r : ℤ) + l - n)) (min l r))
    (k₁ : Fin (P.epsBalancedCode posSet ε).card) :
    let kMin := epsMinPos n ε
    let kMax := epsMaxPos n ε
    let jMin (i k : ℕ) := macaulayRamp ((k : ℤ) + i - n)
    let blockCard (i k j : ℕ) :=
      (P.leftBal posSet i j).card * (P.rightBal posSet (n - i) (k - j)).card
    let pref₁ := ∑ i ∈ Finset.Ico 1 l, ∑ k ∈ Finset.Icc kMin kMax,
      ∑ j ∈ Finset.Icc (jMin i k) (min i k), blockCard i k j
    let curr₁ := ∑ i ∈ Finset.Icc 1 l, ∑ k ∈ Finset.Icc kMin kMax,
      ∑ j ∈ Finset.Icc (jMin i k) (min i k), blockCard i k j
    let k₂ := k₁.1 - pref₁
    let pref₂ := ∑ k ∈ Finset.Ico kMin r,
      ∑ j ∈ Finset.Icc (jMin l k) (min l k), blockCard l k j
    let curr₂ := ∑ k ∈ Finset.Icc kMin r,
      ∑ j ∈ Finset.Icc (jMin l k) (min l k), blockCard l k j
    let k₃ := k₂ - pref₂
    let pref₃ := ∑ j ∈ Finset.Ico (jMin l r) m, blockCard l r j
    let curr₃ := ∑ j ∈ Finset.Icc (jMin l r) m, blockCard l r j
    let k₄ := k₃ - pref₃
    ((epsBalancedUnrank P posSet ε eL eR k₁).1 ∈
        wordMul (P.leftBal posSet l m) (P.rightBal posSet (n - l) (r - m)) ↔
      (pref₁ ≤ k₁.1 ∧ k₁.1 < curr₁) ∧ (pref₂ ≤ k₂ ∧ k₂ < curr₂) ∧
        (pref₃ ≤ k₃ ∧ k₃ < curr₃)) ∧
    (pref₁ ≤ k₁.1 ∧ k₁.1 < curr₁ → pref₂ ≤ k₂ ∧ k₂ < curr₂ → pref₃ ≤ k₃ ∧ k₃ < curr₃ →
      ∃ (hL : k₄ / (P.rightBal posSet (n - l) (r - m)).card < (P.leftBal posSet l m).card)
        (hR : k₄ % (P.rightBal posSet (n - l) (r - m)).card <
          (P.rightBal posSet (n - l) (r - m)).card),
        (epsBalancedUnrank P posSet ε eL eR k₁).1 =
          (eL l m ⟨k₄ / (P.rightBal posSet (n - l) (r - m)).card, hL⟩).1 ++
          (eR (n - l) (r - m) ⟨k₄ % (P.rightBal posSet (n - l) (r - m)).card, hR⟩).1) := by
  dsimp only
  set kMin := epsMinPos n ε; set kMax := epsMaxPos n ε
  let jMin (i k : ℕ) := macaulayRamp ((k : ℤ) + i - n)
  let blockCard (i k j : ℕ) :=
    (P.leftBal posSet i j).card * (P.rightBal posSet (n - i) (k - j)).card
  let f₂ (i k : ℕ) := ∑ j ∈ Finset.Icc (jMin i k) (min i k), blockCard i k j
  let f₁ (i : ℕ) := ∑ k ∈ Finset.Icc kMin kMax, f₂ i k
  let T₃ (i k j : ℕ) :=
    {u : List α // u ∈ P.leftBal posSet i j} ×
      {v : List α // v ∈ P.rightBal posSet (n - i) (k - j)}
  let T₂ (i k : ℕ) := (j : {j : ℕ // j ∈ Finset.Icc (jMin i k) (min i k)}) × T₃ i k j.1
  let T₁ (i : ℕ) := (k : {k : ℕ // k ∈ Finset.Icc kMin kMax}) × T₂ i k.1
  let e₂ (i k : ℕ) : Fin (f₂ i k) ≃ T₂ i k :=
    intervalSigmaUnrank (jMin i k) (min i k) (blockCard i k) (T₃ i k)
      fun j _ ↦ finProdFinEquiv.symm.trans (Equiv.prodCongr (eL i j) (eR (n - i) (k - j)))
  let e₁ (i : ℕ) : Fin (f₁ i) ≃ T₁ i :=
    intervalSigmaUnrank kMin kMax (f₂ i) (T₂ i) fun k _ ↦ e₂ i k
  let kCast : Fin (∑ i ∈ Finset.Icc 1 (n - 1), f₁ i) :=
    finCongr (P.card_epsBalancedCode_repaired posSet ε) k₁
  let p₁ := intervalSigmaUnrank 1 (n - 1) f₁ T₁ (fun i _ ↦ e₁ i) kCast
  have hkCast_eq : kCast.1 = k₁.1 := rfl
  have hunrank_eq :
      (epsBalancedUnrank P posSet ε eL eR k₁).1 = p₁.2.2.2.1.1 ++ p₁.2.2.2.2.1 := rfl
  have hsymm_val : ∀ {i₀ k₀ j₀ : ℕ} (hi₀ : i₀ ∈ Finset.Icc 1 (n - 1))
      (hk₀ : k₀ ∈ Finset.Icc kMin kMax) (hj₀ : j₀ ∈ Finset.Icc (jMin i₀ k₀) (min i₀ k₀))
      (u₀ : {u : List α // u ∈ P.leftBal posSet i₀ j₀})
      (v₀ : {v : List α // v ∈ P.rightBal posSet (n - i₀) (k₀ - j₀)}),
      ((intervalSigmaUnrank 1 (n - 1) f₁ T₁ (fun i _ ↦ e₁ i)).symm
        ⟨⟨i₀, hi₀⟩, ⟨⟨k₀, hk₀⟩, ⟨⟨j₀, hj₀⟩, (u₀, v₀)⟩⟩⟩).1 =
        ∑ i ∈ Finset.Ico 1 i₀, f₁ i + (∑ k ∈ Finset.Ico kMin k₀, f₂ i₀ k +
          (∑ j ∈ Finset.Ico (jMin i₀ k₀) j₀, blockCard i₀ k₀ j +
            (finProdFinEquiv ((eL i₀ j₀).symm u₀, (eR (n - i₀) (k₀ - j₀)).symm v₀)).1)) := by
    intro i₀ k₀ j₀ hi₀ hk₀ hj₀ u₀ v₀
    rw [intervalSigmaUnrank_symm_val]; congr 1
    rw [intervalSigmaUnrank_symm_val]; congr 1
    rw [intervalSigmaUnrank_symm_val]; rfl
  have hexplicit :
      ∀ (h₁ : ∑ i ∈ Finset.Ico 1 l, f₁ i ≤ k₁.1 ∧ k₁.1 < ∑ i ∈ Finset.Icc 1 l, f₁ i)
        (h₂ : ∑ k ∈ Finset.Ico kMin r, f₂ l k ≤ k₁.1 - ∑ i ∈ Finset.Ico 1 l, f₁ i ∧
          k₁.1 - ∑ i ∈ Finset.Ico 1 l, f₁ i < ∑ k ∈ Finset.Icc kMin r, f₂ l k)
        (h₃ : ∑ j ∈ Finset.Ico (jMin l r) m, blockCard l r j ≤
            k₁.1 - ∑ i ∈ Finset.Ico 1 l, f₁ i - ∑ k ∈ Finset.Ico kMin r, f₂ l k ∧
          k₁.1 - ∑ i ∈ Finset.Ico 1 l, f₁ i - ∑ k ∈ Finset.Ico kMin r, f₂ l k <
            ∑ j ∈ Finset.Icc (jMin l r) m, blockCard l r j),
        let k₄ := k₁.1 - ∑ i ∈ Finset.Ico 1 l, f₁ i - ∑ k ∈ Finset.Ico kMin r, f₂ l k -
          ∑ j ∈ Finset.Ico (jMin l r) m, blockCard l r j
        ∃ (hL : k₄ / (P.rightBal posSet (n - l) (r - m)).card < (P.leftBal posSet l m).card)
          (hR : k₄ % (P.rightBal posSet (n - l) (r - m)).card <
            (P.rightBal posSet (n - l) (r - m)).card),
          (epsBalancedUnrank P posSet ε eL eR k₁).1 =
            (eL l m ⟨k₄ / (P.rightBal posSet (n - l) (r - m)).card, hL⟩).1 ++
            (eR (n - l) (r - m) ⟨k₄ % (P.rightBal posSet (n - l) (r - m)).card, hR⟩).1 := by
    intro h₁ h₂ h₃ k₄
    have hm_le : jMin l r ≤ m := (Finset.mem_Icc.mp hm).1
    have hlt_block : k₄ < blockCard l r m := by
      have hsum := sum_Icc_eq_sum_Ico_add (blockCard l r) hm_le; omega
    have hR_pos : 0 < (P.rightBal posSet (n - l) (r - m)).card := by
      by_contra hR0
      have hbz : blockCard l r m = 0 := by simp [blockCard, Nat.eq_zero_of_not_pos hR0]
      omega
    have hL : k₄ / (P.rightBal posSet (n - l) (r - m)).card < (P.leftBal posSet l m).card := by
      dsimp only [blockCard] at hlt_block; exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hR : k₄ % (P.rightBal posSet (n - l) (r - m)).card <
        (P.rightBal posSet (n - l) (r - m)).card := Nat.mod_lt _ hR_pos
    refine ⟨hL, hR, ?_⟩
    let u₀ := eL l m ⟨_, hL⟩; let v₀ := eR (n - l) (r - m) ⟨_, hR⟩
    have hp_eq : p₁ = ⟨⟨l, hl⟩, ⟨⟨r, hr⟩, ⟨⟨m, hm⟩, (u₀, v₀)⟩⟩⟩ := by
      refine (Equiv.eq_symm_apply _).mp (Fin.ext ?_)
      rw [hsymm_val hl hr hm u₀ v₀, hkCast_eq]; simp only [u₀, v₀, Equiv.symm_apply_apply]
      have hdiv : (finProdFinEquiv (⟨k₄ / (P.rightBal posSet (n - l) (r - m)).card, hL⟩,
          ⟨k₄ % (P.rightBal posSet (n - l) (r - m)).card, hR⟩)).1 = k₄ := Nat.mod_add_div k₄ _
      rw [hdiv]; dsimp only [k₄]; omega
    rw [hunrank_eq, hp_eq]
  refine ⟨⟨fun hmem ↦ ?_, fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩, hexplicit⟩
  · rw [hunrank_eq] at hmem; rcases mem_wordMul.mp hmem with ⟨u, hu, v, hv, heq⟩
    have hsp := P.unique_levelSplit p₁.1.2 hl
      (P.leftBal_subset_left _ _ _ p₁.2.2.2.1.2) (P.rightBal_subset_right _ _ _ p₁.2.2.2.2.2)
      (P.leftBal_subset_left _ _ _ hu) (P.rightBal_subset_right _ _ _ hv) heq.symm
    have hl_eq : p₁.1.1 = l := hsp.1
    have hm_eq : p₁.2.2.1.1 = m :=
      (P.mem_leftBal_iff.mp p₁.2.2.2.1.2).2.symm.trans (hsp.2.1 ▸ (P.mem_leftBal_iff.mp hu).2)
    have hm_le_r : m ≤ r := le_trans (Finset.mem_Icc.mp hm).2 (min_le_right _ _)
    have hp_mle : p₁.2.2.1.1 ≤ p₁.2.1.1 :=
      le_trans (Finset.mem_Icc.mp p₁.2.2.1.2).2 (min_le_right _ _)
    have hdiff : p₁.2.1.1 - p₁.2.2.1.1 = r - m :=
      (P.mem_rightBal_iff.mp p₁.2.2.2.2.2).2.symm.trans (hsp.2.2 ▸ (P.mem_rightBal_iff.mp hv).2)
    have hr_eq : p₁.2.1.1 = r := by omega
    have hk_eq : k₁.1 = ((intervalSigmaUnrank 1 (n - 1) f₁ T₁ (fun i _ ↦ e₁ i)).symm p₁).1 :=
      congrArg Fin.val (Equiv.symm_apply_apply _ kCast).symm
    rw [hsymm_val p₁.1.2 p₁.2.1.2 p₁.2.2.1.2 p₁.2.2.2.1 p₁.2.2.2.2] at hk_eq
    have hidx_lt :
        (finProdFinEquiv ((eL p₁.1.1 p₁.2.2.1.1).symm p₁.2.2.2.1,
          (eR (n - p₁.1.1) (p₁.2.1.1 - p₁.2.2.1.1)).symm p₁.2.2.2.2)).1 <
          blockCard p₁.1.1 p₁.2.1.1 p₁.2.2.1.1 := Fin.is_lt _
    have hsum₃_lt :
        ∑ j ∈ Finset.Ico (jMin p₁.1.1 p₁.2.1.1) p₁.2.2.1.1, blockCard p₁.1.1 p₁.2.1.1 j +
          (finProdFinEquiv ((eL p₁.1.1 p₁.2.2.1.1).symm p₁.2.2.2.1,
            (eR (n - p₁.1.1) (p₁.2.1.1 - p₁.2.2.1.1)).symm p₁.2.2.2.2)).1 <
          f₂ p₁.1.1 p₁.2.1.1 := by
      have hle := Finset.sum_le_sum_of_subset (f := blockCard p₁.1.1 p₁.2.1.1)
        (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp p₁.2.2.1.2).2 :
          Finset.Icc (jMin p₁.1.1 p₁.2.1.1) p₁.2.2.1.1 ⊆
            Finset.Icc (jMin p₁.1.1 p₁.2.1.1) (min p₁.1.1 p₁.2.1.1))
      rw [sum_Icc_eq_sum_Ico_add _ (Finset.mem_Icc.mp p₁.2.2.1.2).1] at hle
      change _ + _ ≤ f₂ p₁.1.1 p₁.2.1.1 at hle; omega
    have hsum₂_lt :
        ∑ k ∈ Finset.Ico kMin p₁.2.1.1, f₂ p₁.1.1 k + f₂ p₁.1.1 p₁.2.1.1 ≤ f₁ p₁.1.1 := by
      have hle := Finset.sum_le_sum_of_subset (f := f₂ p₁.1.1)
        (Finset.Icc_subset_Icc_right (a := kMin) (Finset.mem_Icc.mp p₁.2.1.2).2)
      rwa [sum_Icc_eq_sum_Ico_add _ (Finset.mem_Icc.mp p₁.2.1.2).1] at hle
    have hs1 : ∑ i ∈ Finset.Ico 1 p₁.1.1, f₁ i = ∑ i ∈ Finset.Ico 1 l, f₁ i := by rw [hl_eq]
    have hs2 : ∑ k ∈ Finset.Ico kMin p₁.2.1.1, f₂ p₁.1.1 k = ∑ k ∈ Finset.Ico kMin r, f₂ l k := by
      rw [hr_eq]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hl_eq]
    have hs3 : ∑ j ∈ Finset.Ico (jMin p₁.1.1 p₁.2.1.1) p₁.2.2.1.1, blockCard p₁.1.1 p₁.2.1.1 j =
        ∑ j ∈ Finset.Ico (jMin l r) m, blockCard l r j :=
      (show ∀ a b c : ℕ, a = l → b = r → c = m → ∑ j ∈ Finset.Ico (jMin a b) c, blockCard a b j =
          ∑ j ∈ Finset.Ico (jMin l r) m, blockCard l r j from by
        rintro _ _ _ rfl rfl rfl; rfl) p₁.1.1 p₁.2.1.1 p₁.2.2.1.1 hl_eq hr_eq hm_eq
    have hf2_eq : f₂ p₁.1.1 p₁.2.1.1 = f₂ l r :=
      (show ∀ a b : ℕ, a = l → b = r → f₂ a b = f₂ l r from by
        rintro _ _ rfl rfl; rfl) p₁.1.1 p₁.2.1.1 hl_eq hr_eq
    have hf1_eq : f₁ p₁.1.1 = f₁ l := by rw [hl_eq]
    have hbc_eq : blockCard p₁.1.1 p₁.2.1.1 p₁.2.2.1.1 = blockCard l r m :=
      (show ∀ a b c : ℕ, a = l → b = r → c = m → blockCard a b c = blockCard l r m from by
        rintro _ _ _ rfl rfl rfl; rfl) p₁.1.1 p₁.2.1.1 p₁.2.2.1.1 hl_eq hr_eq hm_eq
    have hb1 : ∑ i ∈ Finset.Ico 1 l, f₁ i ≤ k₁.1 ∧ k₁.1 < ∑ i ∈ Finset.Icc 1 l, f₁ i := by
      rw [sum_Icc_eq_sum_Ico_add f₁ (Finset.mem_Icc.mp hl).1]; omega
    have hb2 : ∑ k ∈ Finset.Ico kMin r, f₂ l k ≤ k₁.1 - ∑ i ∈ Finset.Ico 1 l, f₁ i ∧
        k₁.1 - ∑ i ∈ Finset.Ico 1 l, f₁ i < ∑ k ∈ Finset.Icc kMin r, f₂ l k := by
      rw [sum_Icc_eq_sum_Ico_add (f₂ l) (Finset.mem_Icc.mp hr).1]; omega
    have hb3 : ∑ j ∈ Finset.Ico (jMin l r) m, blockCard l r j ≤
          k₁.1 - ∑ i ∈ Finset.Ico 1 l, f₁ i - ∑ k ∈ Finset.Ico kMin r, f₂ l k ∧
        k₁.1 - ∑ i ∈ Finset.Ico 1 l, f₁ i - ∑ k ∈ Finset.Ico kMin r, f₂ l k <
          ∑ j ∈ Finset.Icc (jMin l r) m, blockCard l r j := by
      have hsum3 := sum_Icc_eq_sum_Ico_add (blockCard l r) (Finset.mem_Icc.mp hm).1
      change ∑ y ∈ Finset.Icc (jMin l r) m, blockCard l r y =
        ∑ y ∈ Finset.Ico (jMin l r) m, blockCard l r y + blockCard l r m at hsum3
      omega
    exact ⟨hb1, hb2, hb3⟩
  · obtain ⟨hL, hR, hval⟩ := hexplicit h₁ h₂ h₃; rw [hval]
    exact mem_wordMul.mpr ⟨_, (eL l m ⟨_, hL⟩).2, _, (eR (n - l) (r - m) ⟨_, hR⟩).2, rfl⟩

/-! ### Section 6: Run-length-restricted unranking and boundary run powers -/

section RLL

variable {α : Type*} [Fintype α] [DecidableEq α] {n l : ℕ}

private def rllExtRight (P : RLLPartition α n l) : ℕ → Finset (List α)
  | 0 => ∅
  | 1 => P.right 1
  | k + 2 =>
    if n ≤ k + 2 then ∅
    else ((Finset.Icc 1 (k + 1)).attach.biUnion fun j ↦
      wordMul (P.left j.1) (rllExtRight P (k + 2 - j.1))) \ P.left (k + 2)
  termination_by i => i
  decreasing_by have := (Finset.mem_Icc.mp j.2).1; omega

private lemma rllExtRight_step (P : RLLPartition α n l) {i : ℕ} (hi2 : 2 ≤ i) (hin : i < n) :
    rllExtRight P i =
      ((Finset.Icc 1 (i - 1)).biUnion fun j ↦ wordMul (P.left j) (rllExtRight P (i - j))) \
        P.left i := by
  match i with
  | 0 | 1 => omega
  | k + 2 =>
    simp only [rllExtRight, show ¬ (n ≤ k + 2) by omega, ↓reduceIte]; congr 1; ext w; simp

private lemma rll_right_subset_extRight_and_left (P : RLLPartition α n l) :
    ∀ i : ℕ, P.right i ⊆ rllExtRight P i ∧
      (2 ≤ i → i < n →
        P.left i ⊆ (Finset.Icc 1 (i - 1)).biUnion fun j ↦
          wordMul (P.left j) (rllExtRight P (i - j))) := by
  intro i; induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi0 : i = 0 ∨ n ≤ i
    · have hem := P.outside_empty hi0; exact ⟨by simp [hem.2], fun h2 hlt ↦ by omega⟩
    · push Not at hi0; rcases hi0 with ⟨hi_pos, hi_lt⟩
      by_cases hi1 : i = 1
      · subst hi1; exact ⟨by simp [rllExtRight], fun h2 _ ↦ by omega⟩
      · have hi2 : 2 ≤ i := by omega
        have hsub : P.left i ∪ P.right i ⊆
            (Finset.Icc 1 (i - 1)).biUnion fun j ↦
              wordMul (P.left j) (rllExtRight P (i - j)) := by
          rw [P.union_step hi2 hi_lt]
          refine (rllLevelUnion_subset_full P.left P.right l hi2).trans fun w hw ↦ ?_
          rcases Finset.mem_biUnion.mp hw with ⟨j, hj, hmul⟩
          have hjb := Finset.mem_Icc.mp hj
          exact Finset.mem_biUnion.mpr ⟨j, hj,
            wordMul_mono (Finset.Subset.refl _) (ih (i - j) (by omega)).1 hmul⟩
        refine ⟨?_, fun _ _ ↦ Finset.subset_union_left.trans hsub⟩
        rw [rllExtRight_step P hi2 hi_lt]
        exact fun w hw ↦ Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_union_right _ hw),
          Finset.disjoint_right.mp (P.disjoint_step hi2 hi_lt) hw⟩

private def rllFimmelCompletion (P : RLLPartition α n l) : FimmelPartition α n where
  left := P.left; right := rllExtRight P
  left_one_nonempty := P.left_one_nonempty
  right_one_nonempty := by simpa [rllExtRight] using P.right_one_nonempty
  disjoint_one := by simpa [rllExtRight] using P.disjoint_one
  union_one := by simpa [rllExtRight] using P.union_one
  disjoint_step {i} hi2 hin := by
    rw [rllExtRight_step P hi2 hin, Finset.disjoint_left]
    exact fun w hw hsd ↦ (Finset.mem_sdiff.mp hsd).2 hw
  union_step {i} hi2 hin := by
    rw [rllExtRight_step P hi2 hin]
    exact Finset.union_sdiff_of_subset ((rll_right_subset_extRight_and_left P _).2 hi2 hin)
  outside_empty {i} hi0 := by
    refine ⟨(P.outside_empty hi0).1, ?_⟩; have hn3 := P.three_le_n
    rcases hi0 with rfl | hni
    · simp [rllExtRight]
    · match i with | 0 | 1 => omega | k + 2 => simp [rllExtRight, hni]

private lemma rll_unique_levelSplit (P : RLLPartition α n l) {i j : ℕ}
    (hi : i ∈ Finset.Icc 1 (n - 1)) (hj : j ∈ Finset.Icc 1 (n - 1))
    {u₁ v₁ u₂ v₂ : List α} (hu₁ : u₁ ∈ P.left i) (hv₁ : v₁ ∈ P.right (n - i))
    (hu₂ : u₂ ∈ P.left j) (hv₂ : v₂ ∈ P.right (n - j)) (heq : u₁ ++ v₁ = u₂ ++ v₂) :
    i = j ∧ u₁ = u₂ ∧ v₁ = v₂ :=
  (rllFimmelCompletion P).unique_levelSplit hi hj hu₁
    ((rll_right_subset_extRight_and_left P (n - i)).1 hv₁) hu₂
    ((rll_right_subset_extRight_and_left P (n - j)).1 hv₂) heq

private lemma rll_not_mem_leftStep (P : RLLPartition α n l) {j : ℕ}
    (hj : j ∈ Finset.Icc 2 (n - 1)) {u v : List α} (hu : u ∈ P.left j)
    (hv : v ∈ P.right (n - j)) : u ++ v ∉ rllLeftStep P.left P.right l n := by
  intro hX; have hn3 := P.three_le_n; have hjb := Finset.mem_Icc.mp hj
  rcases mem_rllLeftStep_iff.mp hX with ⟨u₁, hu₁, y₁, hy₁, _, h1⟩
  have hsp := rll_unique_levelSplit P (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hu₁ hy₁ hu hv h1
  omega

private lemma rll_not_mem_rightStep (P : RLLPartition α n l) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (n - 2)) {u v : List α} (hu : u ∈ P.left j)
    (hv : v ∈ P.right (n - j)) : u ++ v ∉ rllRightStep P.left P.right l n := by
  intro hY; have hn3 := P.three_le_n; have hjb := Finset.mem_Icc.mp hj
  have hsub1 : n - (n - 1) = 1 := by omega
  rcases mem_rllRightStep_iff.mp hY with ⟨y₁, hy₁, v₁, hv₁, _, h1⟩
  have hv₁' : v₁ ∈ P.right (n - (n - 1)) := by rwa [hsub1]
  have hsp := rll_unique_levelSplit P (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hy₁ hv₁' hu hv h1
  omega

private lemma rllCode_card_split (P : RLLPartition α n l) :
    P.code.card =
      (rllLeftStep P.left P.right l n).card +
        ((rllRightStep P.left P.right l n).card +
          ∑ j ∈ Finset.Icc 2 (n - 2), (P.left j).card * (P.right (n - j)).card) := by
  have hn3 := P.three_le_n; have hsub1 : n - (n - 1) = 1 := by omega
  let Xn := rllLeftStep P.left P.right l n; let Yn := rllRightStep P.left P.right l n
  let M := (Finset.Icc 2 (n - 2)).biUnion fun j ↦ wordMul (P.left j) (P.right (n - j))
  have hXY : Disjoint Xn Yn := Finset.disjoint_left.mpr fun w hwX hwY ↦ by
    rcases mem_rllRightStep_iff.mp hwY with ⟨y, hy, v, hv, _, rfl⟩
    exact rll_not_mem_leftStep P (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hy
      (by rwa [hsub1]) hwX
  have hXYM : Disjoint (Xn ∪ Yn) M := Finset.disjoint_left.mpr fun w hwXY hwM ↦ by
    rcases Finset.mem_biUnion.mp hwM with ⟨j, hj, hmul⟩
    have hjb := Finset.mem_Icc.mp hj
    rcases mem_wordMul.mp hmul with ⟨u', hu', v', hv', rfl⟩
    rcases Finset.mem_union.mp hwXY with hwX | hwY
    · exact rll_not_mem_leftStep P (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hu' hv' hwX
    · exact rll_not_mem_rightStep P (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hu' hv' hwY
  have hM_card : M.card =
      ∑ j ∈ Finset.Icc 2 (n - 2), (P.left j).card * (P.right (n - j)).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjb := Finset.mem_Icc.mp hj
      refine card_wordMul_of_injOn fun u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ heq ↦ ?_
      have hsp := rll_unique_levelSplit P (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hu₁ hv₁ hu₂ hv₂ heq
      exact ⟨hsp.2.1, hsp.2.2⟩
    · intro j₁ hj₁ j₂ hj₂ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro w hw₁ hw₂; have h1b := Finset.mem_Icc.mp hj₁; have h2b := Finset.mem_Icc.mp hj₂
      rcases mem_wordMul.mp hw₁ with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
      rcases mem_wordMul.mp hw₂ with ⟨u₂, hu₂, v₂, hv₂, heq⟩
      exact hij (rll_unique_levelSplit P (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hu₁ hv₁ hu₂ hv₂ heq.symm).1
  rw [P.code_def]; change (Xn ∪ Yn ∪ M).card = _
  rw [Finset.card_union_of_disjoint hXYM, Finset.card_union_of_disjoint hXY, hM_card, add_assoc]

end RLL

private noncomputable def filteredWordMulUnrank {α : Type*} [DecidableEq α]
    (A B : Finset (List α)) (cond : List α × List α → Prop) [DecidablePred cond]
    (S : Finset (List α)) (hS : S = ((A ×ˢ B).filter cond).image fun p ↦ p.1 ++ p.2)
    (hinj : ∀ u₁ ∈ A, ∀ v₁ ∈ B, ∀ u₂ ∈ A, ∀ v₂ ∈ B, u₁ ++ v₁ = u₂ ++ v₂ → u₁ = u₂ ∧ v₁ = v₂)
    (eA : Fin A.card ≃ {u // u ∈ A}) (eB : Fin B.card ≃ {v // v ∈ B}) :
    Fin S.card ≃ {w // w ∈ S} :=
  let pairEquiv : Fin (A.card * B.card) ≃ {u // u ∈ A} × {v // v ∈ B} :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr eA eB)
  let validIdx : Finset (Fin (A.card * B.card)) :=
    Finset.univ.filter fun t ↦ cond ((pairEquiv t).1.1, (pairEquiv t).2.1)
  let g : Fin (A.card * B.card) → List α := fun t ↦ (pairEquiv t).1.1 ++ (pairEquiv t).2.1
  have hg_img : validIdx.image g = S := by
    rw [hS]; ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      g, validIdx]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨((pairEquiv t).1.1, (pairEquiv t).2.1),
        ⟨⟨(pairEquiv t).1.2, (pairEquiv t).2.2⟩, ht⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hc⟩, rfl⟩
      refine ⟨pairEquiv.symm (⟨u, hu⟩, ⟨v, hv⟩), ?_, ?_⟩ <;> simp [pairEquiv.apply_symm_apply, hc]
  have hg_inj : Set.InjOn g ↑validIdx := fun t₁ _ t₂ _ heq ↦ by
    have hsp := hinj _ (pairEquiv t₁).1.2 _ (pairEquiv t₁).2.2
      _ (pairEquiv t₂).1.2 _ (pairEquiv t₂).2.2 heq
    exact pairEquiv.injective (Prod.ext (Subtype.ext hsp.1) (Subtype.ext hsp.2))
  have hcard : S.card = validIdx.card := by rw [← hg_img, Finset.card_image_of_injOn hg_inj]
  ((finCongr hcard).trans (validIdx.orderIsoOfFin rfl).toEquiv).trans
    ((Equiv.Set.imageOfInjOn g ↑validIdx hg_inj).trans
      (Equiv.subtypeEquivRight fun w ↦ by
        rw [← hg_img, Set.mem_image, Finset.mem_image]; simp only [Finset.mem_coe]))

/-- Unranking bijection `Fin P.code.card ≃ {w // w ∈ P.code}` for an `RLLPartition`, decomposing
`P.code` disjointly into `rllLeftStep`, `rllRightStep`, and `j ∈ [2, n - 2]` interior blocks. -/
noncomputable def rllCodeUnrank {α : Type*} [Fintype α] [DecidableEq α] {n l : ℕ}
    (P : RLLPartition α n l)
    (eL : ∀ j, Fin (P.left j).card ≃ {w // w ∈ P.left j})
    (eR : ∀ j, Fin (P.right j).card ≃ {w // w ∈ P.right j}) :
    Fin P.code.card ≃ {w // w ∈ P.code} :=
  have hn3 : 3 ≤ n := P.three_le_n
  have hsub1 : n - (n - 1) = 1 := by omega
  let eX : Fin (rllLeftStep P.left P.right l n).card ≃
      {w : List α // w ∈ rllLeftStep P.left P.right l n} :=
    filteredWordMulUnrank (P.left 1) (P.right (n - 1))
      (fun p ↦ if h : p.1.length = 1 then List.leadingRun (p.1[0]'(by omega)) p.2 ≤ l - 1
        else True)
      (rllLeftStep P.left P.right l n) (rllLeftStep_def P.left P.right l n)
      (fun u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ heq ↦ by
        have hsp := rll_unique_levelSplit P (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hu₁ hv₁ hu₂ hv₂ heq
        exact ⟨hsp.2.1, hsp.2.2⟩) (eL 1) (eR (n - 1))
  let eY : Fin (rllRightStep P.left P.right l n).card ≃
      {w : List α // w ∈ rllRightStep P.left P.right l n} :=
    filteredWordMulUnrank (P.left (n - 1)) (P.right 1)
      (fun p ↦ if h : p.2.length = 1 then
        List.leadingRun (p.2[0]'(by omega)) p.1.reverse ≤ l - 1 else True)
      (rllRightStep P.left P.right l n) (rllRightStep_def P.left P.right l n)
      (fun u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ heq ↦ by
        have hv₁' : v₁ ∈ P.right (n - (n - 1)) := by rwa [hsub1]
        have hv₂' : v₂ ∈ P.right (n - (n - 1)) := by rwa [hsub1]
        have hsp := rll_unique_levelSplit P (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hu₁ hv₁' hu₂ hv₂' heq
        exact ⟨hsp.2.1, hsp.2.2⟩) (eL (n - 1)) (eR 1)
  let eMid :
      Fin (∑ j ∈ Finset.Icc 2 (n - 2), (P.left j).card * (P.right (n - j)).card) ≃
        (j : {j : ℕ // j ∈ Finset.Icc 2 (n - 2)}) ×
          ({u : List α // u ∈ P.left j.1} × {v : List α // v ∈ P.right (n - j.1)}) :=
    intervalSigmaUnrank 2 (n - 2) (fun j ↦ (P.left j).card * (P.right (n - j)).card)
      (fun j ↦ {u : List α // u ∈ P.left j} × {v : List α // v ∈ P.right (n - j)})
      (fun j _ ↦ finProdFinEquiv.symm.trans (Equiv.prodCongr (eL j) (eR (n - j))))
  let eSum : Fin P.code.card ≃
      {w : List α // w ∈ rllLeftStep P.left P.right l n} ⊕
        ({w : List α // w ∈ rllRightStep P.left P.right l n} ⊕
          ((j : {j : ℕ // j ∈ Finset.Icc 2 (n - 2)}) ×
            ({u : List α // u ∈ P.left j.1} × {v : List α // v ∈ P.right (n - j.1)}))) :=
    (finCongr (rllCode_card_split P)).trans
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr eX (finSumFinEquiv.symm.trans (Equiv.sumCongr eY eMid))))
  let eOut :
      {w : List α // w ∈ rllLeftStep P.left P.right l n} ⊕
          ({w : List α // w ∈ rllRightStep P.left P.right l n} ⊕
            ((j : {j : ℕ // j ∈ Finset.Icc 2 (n - 2)}) ×
              ({u : List α // u ∈ P.left j.1} × {v : List α // v ∈ P.right (n - j.1)}))) ≃
        {w : List α // w ∈ P.code} :=
    { toFun := fun
        | Sum.inl w => ⟨w.1, by
            rw [P.code_def]; exact Finset.mem_union_left _ (Finset.mem_union_left _ w.2)⟩
        | Sum.inr (Sum.inl w) => ⟨w.1, by
            rw [P.code_def]; exact Finset.mem_union_left _ (Finset.mem_union_right _ w.2)⟩
        | Sum.inr (Sum.inr ⟨j, u, v⟩) => ⟨u.1 ++ v.1, by
            rw [P.code_def]
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j.1, j.2, mem_wordMul.mpr ⟨_, u.2, _, v.2, rfl⟩⟩)⟩
      invFun := fun ⟨w, hw⟩ ↦
        if hwX : w ∈ rllLeftStep P.left P.right l n then Sum.inl ⟨w, hwX⟩
        else if hwY : w ∈ rllRightStep P.left P.right l n then Sum.inr (Sum.inl ⟨w, hwY⟩)
        else
          let j := findLevelSplit (rllFimmelCompletion P) n w (n - 2)
          have hspec : j ∈ Finset.Icc 2 (n - 2) ∧
              w.take j ∈ P.left j ∧ w.drop j ∈ P.right (n - j) := by
            have hw' := hw; rw [P.code_def] at hw'
            rcases Finset.mem_union.mp hw' with hwXY | hwM
            · exact (Finset.mem_union.mp hwXY).elim (False.elim ∘ hwX) (False.elim ∘ hwY)
            · rcases Finset.mem_biUnion.mp hwM with ⟨j₀, hj₀, hmul⟩
              rcases mem_wordMul.mp hmul with ⟨u, hu, v, hv, heq⟩
              have hj₀_b := Finset.mem_Icc.mp hj₀
              have hj_eq : j = j₀ := by
                simpa [j, heq] using findLevelSplit_eq_of_split (rllFimmelCompletion P)
                  (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hu
                  ((rll_right_subset_extRight_and_left P (n - j₀)).1 hv) (n - 2) hj₀_b.2
                  (by omega)
              subst hj_eq; have hu_len : u.length = j := P.length_of_mem_left hu
              exact ⟨hj₀, (by rw [← heq, ← hu_len, List.take_left] : w.take j = u) ▸ hu,
                (by rw [← heq, ← hu_len, List.drop_left] : w.drop j = v) ▸ hv⟩
          Sum.inr (Sum.inr ⟨⟨j, hspec.1⟩, ⟨⟨w.take j, hspec.2.1⟩, ⟨w.drop j, hspec.2.2⟩⟩⟩)
      left_inv := fun x ↦ by
        rcases x with w | w | ⟨⟨j, hj⟩, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩⟩
        · simp [w.2]
        · have hdisj : w.1 ∉ rllLeftStep P.left P.right l n := by
            rcases mem_rllRightStep_iff.mp w.2 with ⟨y, hy, v₂, hv₂, _, heq⟩
            rw [← heq]
            exact rll_not_mem_leftStep P (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hy
              (by rwa [hsub1])
          simp [hdisj, w.2]
        · dsimp only at hu hv
          have hjb := Finset.mem_Icc.mp hj
          have hnotX := rll_not_mem_leftStep P (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hu hv
          have hnotY := rll_not_mem_rightStep P (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hu hv
          simp only [hnotX, ↓reduceDIte, hnotY]
          congr 2
          have hinj : ∀ {p₁ p₂ : (j : {j : ℕ // j ∈ Finset.Icc 2 (n - 2)}) ×
              ({u : List α // u ∈ P.left j.1} × {v : List α // v ∈ P.right (n - j.1)})},
              p₁.2.1.1 ++ p₁.2.2.1 = p₂.2.1.1 ++ p₂.2.2.1 → p₁ = p₂ := by
            intro ⟨⟨j₁, hj₁⟩, ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩⟩
                  ⟨⟨j₂, hj₂⟩, ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩⟩ heq
            dsimp only at hu₁ hv₁ hu₂ hv₂
            have h1 := Finset.mem_Icc.mp hj₁
            have h2 := Finset.mem_Icc.mp hj₂
            rcases rll_unique_levelSplit P (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hu₁ hv₁ hu₂ hv₂ heq with
              ⟨rfl, rfl, rfl⟩
            rfl
          exact hinj (List.take_append_drop _ (u ++ v))
      right_inv := fun ⟨w, hw⟩ ↦ by
        dsimp only; split_ifs <;> first | rfl | exact Subtype.ext (List.take_append_drop _ w) }
  eSum.trans eOut

/-- Set of boundary run-power pairs `{(x^k, y^m) | x ∈ P.left 1, y ∈ P.right 1, 0 < k < l,
0 < m < l}` associated with an `RLLPartition`. -/
def rllBoundaryPowers {α : Type*} [Fintype α] [DecidableEq α] {n l : ℕ}
    (P : RLLPartition α n l) : Finset (List α × List α) :=
  ((P.left 1 ×ˢ Finset.Ioo 0 l).image fun uk ↦ (List.replicate uk.2 uk.1).flatten) ×ˢ
    ((P.right 1 ×ˢ Finset.Ioo 0 l).image fun vm ↦ (List.replicate vm.2 vm.1).flatten)

lemma rllBoundaryPowers_def {α : Type*} [Fintype α] [DecidableEq α] {n l : ℕ}
    (P : RLLPartition α n l) :
    rllBoundaryPowers P =
      ((P.left 1 ×ˢ Finset.Ioo 0 l).image fun uk ↦ (List.replicate uk.2 uk.1).flatten) ×ˢ
        ((P.right 1 ×ˢ Finset.Ioo 0 l).image fun vm ↦ (List.replicate vm.2 vm.1).flatten) := by
  rfl

@[simp, grind =] lemma mem_rllBoundaryPowers_iff {α : Type*} [Fintype α] [DecidableEq α]
    {n l : ℕ} (P : RLLPartition α n l) {p : List α × List α} :
    p ∈ rllBoundaryPowers P ↔
      (∃ u ∈ P.left 1, ∃ k, 0 < k ∧ k < l ∧ (List.replicate k u).flatten = p.1) ∧
      (∃ v ∈ P.right 1, ∃ m, 0 < m ∧ m < l ∧ (List.replicate m v).flatten = p.2) := by
  simp only [rllBoundaryPowers_def, Finset.mem_product, Finset.mem_image, Finset.mem_Ioo,
    Prod.exists]
  exact ⟨fun ⟨⟨u, k, ⟨hu, hk0, hkl⟩, h1⟩, ⟨v, m, ⟨hv, hm0, hml⟩, h2⟩⟩ ↦
      ⟨⟨u, hu, k, hk0, hkl, h1⟩, ⟨v, hv, m, hm0, hml, h2⟩⟩,
    fun ⟨⟨u, hu, k, hk0, hkl, h1⟩, ⟨v, hv, m, hm0, hml, h2⟩⟩ ↦
      ⟨⟨u, k, ⟨hu, hk0, hkl⟩, h1⟩, ⟨v, m, ⟨hv, hm0, hml⟩, h2⟩⟩⟩

private lemma length_flatten_replicate_of_len_one {α : Type*} (k : ℕ) {u : List α}
    (hu : u.length = 1) : (List.replicate k u).flatten.length = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, List.length_append, hu, ih]; omega

private lemma injOn_flatten_replicate_of_len_one {α : Type*} {S : Finset (List α)} {l : ℕ}
    (hlen : ∀ u ∈ S, u.length = 1) :
    Set.InjOn (fun uk : List α × ℕ ↦ (List.replicate uk.2 uk.1).flatten)
      ↑(S ×ˢ Finset.Ioo 0 l) := by
  rintro ⟨u₁, k₁⟩ h₁ ⟨u₂, k₂⟩ h₂ heq
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Ioo] at h₁ h₂
  have hu₁_len : u₁.length = 1 := hlen u₁ h₁.1; have hu₂_len : u₂.length = 1 := hlen u₂ h₂.1
  have hlen_eq : k₁ = k₂ := by
    have h := congrArg List.length heq
    rwa [length_flatten_replicate_of_len_one k₁ hu₁_len,
      length_flatten_replicate_of_len_one k₂ hu₂_len] at h
  subst hlen_eq; rcases Nat.exists_eq_succ_of_ne_zero h₁.2.1.ne' with ⟨k', rfl⟩
  have htake : u₁ = u₂ := by
    have h := congrArg (List.take 1) heq; dsimp only at h
    rwa [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons,
      ← hu₁_len, List.take_left, hu₁_len, ← hu₂_len, List.take_left] at h
  exact Prod.ext htake rfl

/-- Exact cardinality `((l - 1) * |P.left 1|) * ((l - 1) * |P.right 1|)` of
`rllBoundaryPowers P`. -/
theorem card_rllBoundaryPowers {α : Type*} [Fintype α] [DecidableEq α] {n l : ℕ}
    (P : RLLPartition α n l) :
    (rllBoundaryPowers P).card = ((l - 1) * (P.left 1).card) * ((l - 1) * (P.right 1).card) := by
  have hL := injOn_flatten_replicate_of_len_one (l := l) fun u hu ↦ P.length_of_mem_left hu
  have hR := injOn_flatten_replicate_of_len_one (l := l) fun v hv ↦ P.length_of_mem_right hv
  rw [rllBoundaryPowers_def, Finset.card_product, Finset.card_image_of_injOn hL,
    Finset.card_image_of_injOn hR, Finset.card_product, Finset.card_product, Nat.card_Ioo]
  simp only [tsub_zero]; ring

private def rllSidePowerEquiv {α : Type*} [DecidableEq α] (l : ℕ) (hl1 : 1 ≤ l)
    (S : Finset (List α)) (hlen : ∀ u ∈ S, u.length = 1) (eS : Fin S.card ≃ {u // u ∈ S}) :
    Fin ((l - 1) * S.card) ≃
      {w // w ∈ (S ×ˢ Finset.Ioo 0 l).image fun uk ↦ (List.replicate uk.2 uk.1).flatten} :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin (l - 1))) eS).trans
    { toFun := fun ku ↦ ⟨(List.replicate (ku.1.1 + 1) ku.2.1).flatten,
        Finset.mem_image.mpr ⟨(ku.2.1, ku.1.1 + 1),
          Finset.mem_product.mpr ⟨ku.2.2, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩, rfl⟩⟩
      invFun := fun ⟨w, hw⟩ ↦
        ⟨⟨w.length - 1, by
          rcases Finset.mem_image.mp hw with ⟨⟨u, k⟩, huk, rfl⟩
          obtain ⟨hu, hk0, hkl⟩ := by simpa using huk
          rw [length_flatten_replicate_of_len_one k (hlen u hu)]; omega⟩,
        ⟨w.take 1, by
          rcases Finset.mem_image.mp hw with ⟨⟨u, k⟩, huk, rfl⟩
          obtain ⟨hu, hk0, _⟩ := by simpa using huk
          rcases Nat.exists_eq_succ_of_ne_zero hk0.ne' with ⟨k', rfl⟩
          rwa [List.replicate_succ, List.flatten_cons, ← hlen u hu, List.take_left]⟩⟩
      left_inv := fun ⟨⟨k₁, hk₁⟩, ⟨u₁, hu₁⟩⟩ ↦ by
        have hfl := length_flatten_replicate_of_len_one (k₁ + 1) (hlen u₁ hu₁)
        have htk : (List.replicate (k₁ + 1) u₁).flatten.take 1 = u₁ := by
          rw [List.replicate_succ, List.flatten_cons, ← hlen u₁ hu₁, List.take_left]
        exact Prod.ext (Fin.ext (by simp [hfl])) (Subtype.ext htk)
      right_inv := fun ⟨w, hw⟩ ↦ by
        rcases Finset.mem_image.mp hw with ⟨⟨u, k⟩, huk, rfl⟩
        obtain ⟨hu, hk0, _⟩ := by simpa using huk
        rcases Nat.exists_eq_succ_of_ne_zero hk0.ne' with ⟨k', rfl⟩
        have hfl := length_flatten_replicate_of_len_one (k' + 1) (hlen u hu)
        have htk : (List.replicate (k' + 1) u).flatten.take 1 = u := by
          rw [List.replicate_succ, List.flatten_cons, ← hlen u hu, List.take_left]
        exact Subtype.ext (by simp [hfl, htk]) })

/-- Unranking bijection `Fin (rllBoundaryPowers P).card ≃ {p // p ∈ rllBoundaryPowers P}` given
orderings `eL1` on `P.left 1` and `eR1` on `P.right 1`. -/
def rllBoundaryPowersUnrank {α : Type*} [Fintype α] [DecidableEq α] {n l : ℕ}
    (P : RLLPartition α n l)
    (eL1 : Fin (P.left 1).card ≃ {u // u ∈ P.left 1})
    (eR1 : Fin (P.right 1).card ≃ {v // v ∈ P.right 1}) :
    Fin (rllBoundaryPowers P).card ≃ {p // p ∈ rllBoundaryPowers P} :=
  ((finCongr (card_rllBoundaryPowers P)).trans
    (finProdFinEquiv.symm.trans
      (Equiv.prodCongr
        (rllSidePowerEquiv l P.one_le_l (P.left 1) (fun u hu ↦ P.length_of_mem_left hu) eL1)
        (rllSidePowerEquiv l P.one_le_l (P.right 1) (fun v hv ↦ P.length_of_mem_right hv) eR1))))
    |>.trans
    { toFun := fun ab ↦ ⟨(ab.1.1, ab.2.1), by
        rw [rllBoundaryPowers_def]; exact Finset.mem_product.mpr ⟨ab.1.2, ab.2.2⟩⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ ↦
        have h := Finset.mem_product.mp (by rwa [rllBoundaryPowers_def] at hab)
        (⟨a, h.1⟩, ⟨b, h.2⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

/-! ### Section 7: List Hamming distance, TauCeti bridge, and codeword split additivity -/

/-- Hamming distance between two lists `x, y : List α`, defined as the number of paired positions
at which they differ. -/
def wordHammingDist {α : Type*} [DecidableEq α] (x y : List α) : ℕ :=
  (x.zip y).countP (fun p ↦ p.1 ≠ p.2)

lemma wordHammingDist_def {α : Type*} [DecidableEq α] (x y : List α) :
    wordHammingDist x y = (x.zip y).countP (fun p ↦ p.1 ≠ p.2) := by rfl

private lemma countP_zip_eq_hammingDist {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (x y : List α) (hx : x.length = n) (hy : y.length = n),
      (x.zip y).countP (fun p ↦ p.1 ≠ p.2) =
        hammingDist (fun i : Fin n ↦ x[i.1]'(by omega)) (fun i : Fin n ↦ y[i.1]'(by omega))
  | 0, x, y, hx, hy => by
    obtain rfl : x = [] := List.length_eq_zero_iff.mp hx
    obtain rfl : y = [] := List.length_eq_zero_iff.mp hy; simp [hammingDist]
  | n + 1, a :: x', b :: y', hx, hy => by
    have ih := countP_zip_eq_hammingDist n x' y' (by simpa using hx) (by simpa using hy)
    rw [hammingDist] at ih
    simp only [List.zip_cons_cons, List.countP_cons]
    rw [hammingDist, Fin.card_filter_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [← ih]; by_cases hab : a = b <;> simp [hab, add_comm]

/-- Bridge between list-based `wordHammingDist` and `Mathlib` / `TauCeti` coordinate-indexed
`hammingDist` for words of equal length `n`. -/
theorem wordHammingDist_eq_hammingDist {α : Type*} [DecidableEq α] {n : ℕ}
    {x y : List α} (hx : x.length = n) (hy : y.length = n) :
    wordHammingDist x y =
      hammingDist (fun i : Fin n ↦ x[i.1]'(by omega)) (fun i : Fin n ↦ y[i.1]'(by omega)) :=
  countP_zip_eq_hammingDist n x y hx hy

/-- Additivity of `wordHammingDist` under equal-length list concatenation, proved via
`Equiv.hammingDist_comp finSumFinEquiv` and `TauCeti.hammingDist_sumElim`. -/
theorem wordHammingDist_append {α : Type*} [DecidableEq α] {x z y w : List α}
    (hxz : x.length = z.length) (hyw : y.length = w.length) :
    wordHammingDist (x ++ y) (z ++ w) = wordHammingDist x z + wordHammingDist y w := by
  set m := x.length; set k := y.length
  have hlen1 : (x ++ y).length = m + k := List.length_append
  have hlen2 : (z ++ w).length = m + k := by simp [List.length_append, hxz, hyw, m, k]
  rw [wordHammingDist_eq_hammingDist hlen1 hlen2,
    wordHammingDist_eq_hammingDist (rfl : x.length = m) hxz.symm,
    wordHammingDist_eq_hammingDist (rfl : y.length = k) hyw.symm]
  let fx : Fin m → α := fun i ↦ x[i.1]; let fy : Fin k → α := fun j ↦ y[j.1]
  let fz : Fin m → α := fun i ↦ z[i.1]'(by omega); let fw : Fin k → α := fun j ↦ w[j.1]'(by omega)
  have hcomp_xy :
      (fun t : Fin (m + k) ↦ (x ++ y)[t.1]'(by omega)) ∘ finSumFinEquiv = Sum.elim fx fy := by
    ext t; rcases t with i | j
    · simp [fx, List.getElem_append_left i.2]
    · have hge : x.length ≤ (finSumFinEquiv (Sum.inr j) : Fin (m + k)).1 := by simp [m]
      simp only [Function.comp_apply, Sum.elim_inr, fy]
      rw [List.getElem_append_right hge]; congr 1; simp [m]
  have hcomp_zw :
      (fun t : Fin (m + k) ↦ (z ++ w)[t.1]'(by omega)) ∘ finSumFinEquiv = Sum.elim fz fw := by
    ext t; rcases t with i | j
    · simp [fz, List.getElem_append_left (by omega : i.1 < z.length)]
    · have hge : z.length ≤ (finSumFinEquiv (Sum.inr j) : Fin (m + k)).1 := by simp [m, hxz]
      simp only [Function.comp_apply, Sum.elim_inr, fw]
      rw [List.getElem_append_right hge]; congr 1; simp [m, hxz]
  rw [← Equiv.hammingDist_comp finSumFinEquiv, hcomp_xy, hcomp_zw, TauCeti.hammingDist_sumElim]

namespace FimmelPartition

/-- For `x, z ∈ P.left i` and `y, w ∈ P.right (j - i)`, the Hamming distance satisfies
`d_H(x ++ y, z ++ w) = d_H(x, z) + d_H(y, w)`. -/
theorem wordHammingDist_codeSplit {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : FimmelPartition α n) {i j : ℕ} {x z y w : List α}
    (hx : x ∈ P.left i) (hz : z ∈ P.left i)
    (hy : y ∈ P.right (j - i)) (hw : w ∈ P.right (j - i)) :
    wordHammingDist (x ++ y) (z ++ w) = wordHammingDist x z + wordHammingDist y w :=
  wordHammingDist_append ((P.length_of_mem_left hx).trans (P.length_of_mem_left hz).symm)
    ((P.length_of_mem_right hy).trans (P.length_of_mem_right hw).symm)

end FimmelPartition

end Papers.arxiv_2410_18458
