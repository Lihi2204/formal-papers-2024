module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Yan, "Descents and
   inversions in powers of permutations", arXiv:2408.01211, https://arxiv.org/abs/2408.01211.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Excedance

/-!
# Grassmannian Permutations Whose Powers Remain Grassmannian

Formalization of Section 3.1 (`\label{lemma:k-1isid}`, `\label{claim:pi^knot1n}`) and
Theorem 1.3 (`\label{thr:twiceGrassmanian}`) of Stijn Cambie and Jun Yan,
*Descents and inversions in powers of permutations* (`arXiv:2408.01211`).

## Main declarations

* `Papers.«arxiv-2408.01211».descentCount_revPerm_conj`: conjugation by `Fin.revPerm` preserves
  `Equiv.Perm.descentCount`.
* `Papers.«arxiv-2408.01211».descentCount_eq_one_of_grassmannian_ne`: a Grassmannian permutation
  on `Fin (n + 1)` with `π 0 ≠ 0` satisfies `1 ≤ n` and `π.descentCount = 1`.
* `Papers.«arxiv-2408.01211».existsUnique_descent_of_grassmannian_ne`: existence and uniqueness
  of `i : Fin n` with `π i.castSucc = Fin.last n` and `π i.succ = 0`.
* `Papers.«arxiv-2408.01211».strictMono_le_of_descentCount_le_one`,
  `Papers.«arxiv-2408.01211».strictMono_ge_of_descentCount_le_one`: strict monotonicity of a
  Grassmannian permutation to the left and right of its unique descent.
* `Papers.«arxiv-2408.01211».pow_sub_one_eq_one_of_grassmannian` (`\label{lemma:k-1isid}`):
  the technical `π ^ (k - 1) = 1` criterion for `k ≥ 3`.
* `Papers.«arxiv-2408.01211».pow_zero_ne_and_pow_last_ne` (`\label{claim:pi^knot1n}`):
  `(π ^ k) 0 ≠ 0 ∧ (π ^ k) (Fin.last n) ≠ Fin.last n` whenever `(π ^ k).descentCount = 1`.
* `Papers.«arxiv-2408.01211».twiceGrassmannian`,
  `Papers.«arxiv-2408.01211».twiceGrassmannian_finRotate`,
  `Papers.«arxiv-2408.01211».twiceGrassmannian_of_one_le`,
  `Papers.«arxiv-2408.01211».twiceGrassmannian_finRotate_of_one_le`
  (`\label{thr:twiceGrassmanian}`): any Grassmannian permutation `π` with `π 0 ≠ 0`,
  `π (Fin.last n) ≠ Fin.last n`, and `(π ^ k).descentCount = 1` (`k ≥ 3`) is either a cyclic
  shift or satisfies `π ^ (k - 1) = 1`.

## Source correspondence

- `main.tex`:
  - `\label{lemma:k-1isid}` (lines 303--312): `pow_sub_one_eq_one_of_grassmannian`.
  - `\label{claim:pi^knot1n}` (lines 320--329): `pow_zero_ne_and_pow_last_ne`.
  - `\label{thr:twiceGrassmanian}` (lines 88--94, proof lines 315--355): `twiceGrassmannian`,
    `twiceGrassmannian_finRotate`, `twiceGrassmannian_of_one_le`,
    `twiceGrassmannian_finRotate_of_one_le`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01211

open Equiv

/-! ### Reversal conjugation and Grassmannian structural lemmas -/

private def revConj {n : ℕ} (π : Perm (Fin n)) : Perm (Fin n) :=
  (Fin.revPerm : Perm (Fin n)) * π * Fin.revPerm

private lemma revConj_apply {n : ℕ} (π : Perm (Fin n)) (x : Fin n) :
    revConj π x = (π x.rev).rev := rfl

private lemma revConj_revConj {n : ℕ} (π : Perm (Fin n)) : revConj (revConj π) = π :=
  Equiv.ext fun x ↦ by simp [revConj_apply]

private lemma revConj_pow {n : ℕ} (π : Perm (Fin n)) (m : ℕ) :
    revConj π ^ m = revConj (π ^ m) := by
  induction m with
  | zero => exact Equiv.ext fun x ↦ by simp [revConj_apply]
  | succ m ih => exact Equiv.ext fun x ↦ by simp [pow_succ, ih, revConj_apply]

private lemma revConj_eq_one_iff {n : ℕ} {π : Perm (Fin n)} : revConj π = 1 ↔ π = 1 :=
  ⟨fun h ↦ by
    have h1 := congrArg revConj h
    rw [revConj_revConj] at h1
    exact Equiv.ext fun x ↦ by simpa [revConj_apply] using Equiv.congr_fun h1 x,
   fun h ↦ Equiv.ext fun x ↦ by simp [h, revConj_apply]⟩

private lemma revConj_eq_add_iff {n : ℕ} (π : Perm (Fin (n + 1))) (s : Fin (n + 1)) :
    (∀ x : Fin (n + 1), revConj π x = x + s) ↔ ∀ x : Fin (n + 1), π x = x + (-s) := by
  constructor <;> intro h x
  · have hx := congrArg Fin.rev (h x.rev)
    rw [revConj_apply, Fin.rev_rev, Fin.rev_rev, Fin.rev_add, Fin.rev_rev, sub_eq_add_neg] at hx
    exact hx
  · rw [revConj_apply, h x.rev, Fin.rev_add, Fin.rev_rev, sub_neg_eq_add]

private lemma revConj_castSucc_rev {n : ℕ} {π : Perm (Fin (n + 1))} {i : Fin n}
    (hi' : π i.succ = 0) : revConj π i.rev.castSucc = Fin.last n := by
  rw [revConj_apply, Fin.rev_castSucc, Fin.rev_rev, hi', Fin.rev_zero]

private lemma revConj_succ_rev {n : ℕ} {π : Perm (Fin (n + 1))} {i : Fin n}
    (hi : π i.castSucc = Fin.last n) : revConj π i.rev.succ = 0 := by
  rw [revConj_apply, Fin.rev_succ, Fin.rev_rev, hi, Fin.rev_last]

private lemma perm_pow_comm {n : ℕ} (π : Perm (Fin n)) (a b : ℕ) (x : Fin n) :
    (π ^ a) ((π ^ b) x) = (π ^ b) ((π ^ a) x) := by
  rw [← Perm.mul_apply, (Commute.pow_pow_self π a b).eq, Perm.mul_apply]

private lemma perm_pow_sub_one_apply {n : ℕ} (π : Perm (Fin n)) {k : ℕ} (hk : 1 ≤ k) (x : Fin n) :
    π ((π ^ (k - 1)) x) = (π ^ k) x := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rfl

private lemma pow_sub_one_perm_apply {n : ℕ} (π : Perm (Fin n)) {k : ℕ} (hk : 1 ≤ k) (x : Fin n) :
    (π ^ (k - 1)) (π x) = (π ^ k) x := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rfl

/-- Conjugation by `Fin.revPerm` preserves the descent count of a permutation. -/
theorem descentCount_revPerm_conj {n : ℕ} (π : Perm (Fin n)) :
    (Fin.revPerm * π * Fin.revPerm).descentCount = π.descentCount := by
  rcases n with _ | m
  · simp
  · rw [Perm.descentCount_succ_eq_card_filter, Perm.descentCount_succ_eq_card_filter]
    refine Finset.card_bij (fun j _ ↦ j.rev) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun k hk ↦ ⟨k.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev k⟩)
    · rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, by
        simpa [Perm.mul_apply, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_lt_rev] using hj.2⟩
    · rw [Finset.mem_filter] at hk
      simpa [Perm.mul_apply, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_lt_rev] using hk.2

private lemma descentCount_revConj {n : ℕ} (π : Perm (Fin n)) :
    (revConj π).descentCount = π.descentCount :=
  descentCount_revPerm_conj π

private lemma strictMono_on_interval {n : ℕ} {f : Fin (n + 1) → Fin (n + 1)} {l r : Fin (n + 1)}
    (hstep : ∀ j : Fin n, l ≤ j.castSucc → j.succ ≤ r → f j.castSucc < f j.succ) :
    ∀ ⦃a b : Fin (n + 1)⦄, l ≤ a → a < b → b ≤ r → f a < f b := by
  intro a b hla hab hbr
  induction b using Fin.induction with
  | zero => exact absurd hab (Fin.not_lt_zero _)
  | succ j ih =>
    have haj : a ≤ j.castSucc := Fin.le_castSucc_iff.mpr hab
    rcases haj.eq_or_lt with rfl | hlt
    · exact hstep j hla hbr
    · exact (ih hlt (j.castSucc_lt_succ.le.trans hbr)).trans (hstep j (hla.trans haj) hbr)

private lemma strictMono_interval_val_le {n : ℕ} {f : Fin (n + 1) → Fin (n + 1)}
    {l r : Fin (n + 1)}
    (hmono : ∀ ⦃a b : Fin (n + 1)⦄, l ≤ a → a < b → b ≤ r → f a < f b) :
    ∀ ⦃a b : Fin (n + 1)⦄, l ≤ a → a ≤ b → b ≤ r → (f a).val + (b.val - a.val) ≤ (f b).val := by
  intro a b hla hab hbr
  induction b using Fin.induction with
  | zero => have ha0 : a = 0 := Fin.le_zero_iff.mp hab; subst ha0; simp
  | succ j ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · have haj : a ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt
      have ihj : (f a).val + (j.val - a.val) ≤ (f j.castSucc).val :=
        ih haj (j.castSucc_lt_succ.le.trans hbr)
      have hstep : (f j.castSucc).val < (f j.succ).val :=
        hmono (hla.trans haj) j.castSucc_lt_succ hbr
      have hav : a.val ≤ j.val := haj
      change (f a).val + (j.val + 1 - a.val) ≤ (f j.succ).val
      omega

private lemma val_le_of_strictMono_le {n : ℕ} {f : Perm (Fin (n + 1))} {i : Fin n}
    (hL : ∀ ⦃a b : Fin (n + 1)⦄, a ≤ i.castSucc → b ≤ i.castSucc → a < b → f a < f b)
    {a b : Fin (n + 1)} (hab : a ≤ b) (hb : b ≤ i.castSucc) :
    (f a).val + (b.val - a.val) ≤ (f b).val :=
  strictMono_interval_val_le (l := 0) (r := i.castSucc)
    (fun _ _ _ h1 h2 ↦ hL (h1.le.trans h2) h2 h1) (Fin.zero_le a) hab hb

private lemma val_le_of_strictMono_ge {n : ℕ} {f : Perm (Fin (n + 1))} {i : Fin n}
    (hR : ∀ ⦃a b : Fin (n + 1)⦄, i.succ ≤ a → i.succ ≤ b → a < b → f a < f b)
    {a b : Fin (n + 1)} (ha : i.succ ≤ a) (hab : a ≤ b) :
    (f a).val + (b.val - a.val) ≤ (f b).val :=
  strictMono_interval_val_le (l := i.succ) (r := Fin.last n)
    (fun _ _ h1 h2 _ ↦ hR h1 (h1.trans h2.le) h2) ha hab (Fin.le_last b)

private lemma eq_one_of_descentCount_eq_zero {n : ℕ} {π : Perm (Fin n)}
    (h : π.descentCount = 0) : π = 1 := by
  rcases n with _ | m
  · exact Subsingleton.elim _ _
  · rw [Perm.descentCount_succ_eq_card_filter, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at h
    have hmono : StrictMono π := Fin.strictMono_iff_lt_succ.mpr fun j ↦
      lt_of_le_of_ne (not_lt.mp (h (Finset.mem_univ j)))
        (fun heq ↦ Fin.castSucc_lt_succ.ne (π.injective heq))
    have hinv_mono : StrictMono (π⁻¹ : Perm (Fin (m + 1))) := fun a b hab ↦ by
      by_contra hle; exact hab.not_ge (by simpa using hmono.monotone (not_lt.mp hle))
    have hle_self : ∀ (f : Perm (Fin (m + 1))), StrictMono f → ∀ x : Fin (m + 1), x ≤ f x := by
      intro f hf x
      induction x using Fin.induction with
      | zero => exact Fin.zero_le _
      | succ j ih =>
        exact Fin.castSucc_lt_iff_succ_le.mp (lt_of_le_of_lt ih (hf j.castSucc_lt_succ))
    exact Equiv.ext fun x ↦
      le_antisymm (by simpa using hle_self π⁻¹ hinv_mono (π x)) (hle_self π hmono x)

/-- A Grassmannian permutation on `Fin (n + 1)` with `π 0 ≠ 0` satisfies `1 ≤ n` and
`π.descentCount = 1`. -/
theorem descentCount_eq_one_of_grassmannian_ne {n : ℕ} {π : Perm (Fin (n + 1))}
    (hπ : π.descentCount ≤ 1) (h0 : π 0 ≠ 0) :
    1 ≤ n ∧ π.descentCount = 1 := by
  have hn : 1 ≤ n := by
    by_contra hlt; have hn0 : n = 0 := by omega
    subst hn0; exact h0 (Fin.ext (by omega))
  refine ⟨hn, ?_⟩
  by_contra hne
  exact h0 (by simp [eq_one_of_descentCount_eq_zero (by omega : π.descentCount = 0)])

private lemma descent_unique_of_descentCount_le_one {n : ℕ} {π : Perm (Fin (n + 1))}
    (hπ : π.descentCount ≤ 1) {i : Fin n} (hi : π i.succ < π i.castSucc) :
    ∀ j : Fin n, j ≠ i → π j.castSucc < π j.succ := by
  rw [Perm.descentCount_succ_eq_card_filter] at hπ
  intro j hji; by_contra hle
  have hlt := lt_of_le_of_ne (not_lt.mp hle) (fun heq ↦ Fin.castSucc_lt_succ.ne' (π.injective heq))
  exact hji (Finset.card_le_one.mp hπ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))

/-- If `π.descentCount ≤ 1` and `i` is a descent of `π`, then `π` is strictly increasing on
`{x | x ≤ i.castSucc}`. -/
theorem strictMono_le_of_descentCount_le_one {n : ℕ} {π : Perm (Fin (n + 1))}
    (hπ : π.descentCount ≤ 1) {i : Fin n} (hi : π i.succ < π i.castSucc) :
    ∀ ⦃a b : Fin (n + 1)⦄, a ≤ i.castSucc → b ≤ i.castSucc → a < b → π a < π b :=
  fun a _ _ hb hab ↦ strictMono_on_interval (l := 0) (r := i.castSucc)
    (fun j _ hjr ↦ descent_unique_of_descentCount_le_one hπ hi j fun h ↦
      absurd (h ▸ hjr) (not_le_of_gt j.castSucc_lt_succ)) (Fin.zero_le a) hab hb

/-- If `π.descentCount ≤ 1` and `i` is a descent of `π`, then `π` is strictly increasing on
`{x | i.succ ≤ x}`. -/
theorem strictMono_ge_of_descentCount_le_one {n : ℕ} {π : Perm (Fin (n + 1))}
    (hπ : π.descentCount ≤ 1) {i : Fin n} (hi : π i.succ < π i.castSucc) :
    ∀ ⦃a b : Fin (n + 1)⦄, i.succ ≤ a → i.succ ≤ b → a < b → π a < π b :=
  fun _ _ ha _ hab ↦ strictMono_on_interval (l := i.succ) (r := Fin.last n)
    (fun j hlj _ ↦ descent_unique_of_descentCount_le_one hπ hi j fun h ↦
      absurd (h ▸ hlj) (not_le_of_gt j.castSucc_lt_succ)) ha hab (Fin.le_last _)

/-- A Grassmannian permutation `π` on `Fin (n + 1)` with `π 0 ≠ 0` and
`π (Fin.last n) ≠ Fin.last n` has a unique index `i : Fin n` such that `π i.castSucc = Fin.last n`
and `π i.succ = 0`. -/
theorem existsUnique_descent_of_grassmannian_ne {n : ℕ} {π : Perm (Fin (n + 1))}
    (hπ : π.descentCount ≤ 1) (h0 : π 0 ≠ 0) (hlast : π (Fin.last n) ≠ Fin.last n) :
    ∃! i : Fin n, π i.castSucc = Fin.last n ∧ π i.succ = 0 := by
  have ⟨_, hdes1⟩ := descentCount_eq_one_of_grassmannian_ne hπ h0
  obtain ⟨i, hi_mem⟩ := Finset.card_pos.mp (by
    rw [← Perm.descentCount_succ_eq_card_filter, hdes1]; exact Nat.one_pos)
  have hi : π i.succ < π i.castSucc := (Finset.mem_filter.mp hi_mem).2
  have hL := strictMono_le_of_descentCount_le_one hπ hi
  have hR := strictMono_ge_of_descentCount_le_one hπ hi
  have hi_cast : π i.castSucc = Fin.last n := by
    by_contra hne
    set a := π⁻¹ (Fin.last n)
    have ha : π a = Fin.last n := π.apply_symm_apply _
    rcases le_or_gt a i.castSucc with haL | haR
    · exact (Fin.le_last (π i.castSucc)).not_gt
        (ha ▸ hL haL le_rfl (lt_of_le_of_ne haL fun h ↦ hne (h ▸ ha)))
    · have hlt : π a < π (Fin.last n) :=
        hR (Fin.castSucc_lt_iff_succ_le.mp haR) (Fin.le_last _)
          (lt_of_le_of_ne (Fin.le_last a) fun h ↦ hlast (h ▸ ha))
      rw [ha] at hlt
      exact (Fin.le_last (π (Fin.last n))).not_gt hlt
  have hi_succ : π i.succ = 0 := by
    by_contra hne
    set b := π⁻¹ 0
    have hb : π b = 0 := π.apply_symm_apply _
    rcases le_or_gt b i.castSucc with hbL | hbR
    · have hlt : π 0 < π b :=
        hL (Fin.zero_le _) hbL (lt_of_le_of_ne (Fin.zero_le b) fun h ↦ h0 (h.symm ▸ hb))
      rw [hb] at hlt
      exact (Fin.zero_le (π 0)).not_gt hlt
    · have hbR' := Fin.castSucc_lt_iff_succ_le.mp hbR
      exact (Fin.zero_le (π i.succ)).not_gt
        (hb ▸ hR le_rfl hbR' (lt_of_le_of_ne hbR' fun h ↦ hne (h.symm ▸ hb)))
  exact ⟨i, ⟨hi_cast, hi_succ⟩, fun j ⟨hj, _⟩ ↦
    Fin.castSucc_inj.mp (π.injective (hj.trans hi_cast.symm))⟩

/-! ### Lemma (`\label{lemma:k-1isid}`) -/

private lemma zero_lt_last_of_fin {n : ℕ} (i : Fin n) : (0 : Fin (n + 1)) < Fin.last n :=
  Fin.lt_def.mpr (by simpa using Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)

/-- Suppose `k ≥ 3`, and `π`, `π ^ k` are Grassmannian permutations on `Fin (n + 1)` with
`π i.castSucc = Fin.last n`, `π i.succ = 0`, `(π ^ k) j.castSucc = Fin.last n`, and
`(π ^ k) j.succ = 0`. If `t ≤ i.val` satisfies `π ⟨i.val - ℓ, _⟩ = ⟨n - ℓ, _⟩` and
`(π ^ k) ⟨j.val - ℓ, _⟩ = ⟨n - ℓ, _⟩` for all `1 ≤ ℓ ≤ t`, and
`π (Fin.last n) = ⟨n - (t + 1), _⟩` and `(π ^ k) (Fin.last n) = ⟨n - (t + 1), _⟩`, then
`i = j` and `π ^ (k - 1) = 1`. -/
theorem pow_sub_one_eq_one_of_grassmannian {n k : ℕ} (hk : 3 ≤ k)
    (π : Perm (Fin (n + 1))) (i j : Fin n)
    (hπ : π.descentCount ≤ 1) (hpow : (π ^ k).descentCount ≤ 1)
    (hi : π i.castSucc = Fin.last n) (hi' : π i.succ = 0)
    (hj : (π ^ k) j.castSucc = Fin.last n) (hj' : (π ^ k) j.succ = 0)
    (t : ℕ) (ht : t ≤ i.val)
    (hℓ : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ t →
      π ⟨i.val - ℓ, by omega⟩ = ⟨n - ℓ, by omega⟩ ∧
      (π ^ k) ⟨j.val - ℓ, by omega⟩ = ⟨n - ℓ, by omega⟩)
    (hlast : π (Fin.last n) = ⟨n - (t + 1), by omega⟩ ∧
      (π ^ k) (Fin.last n) = ⟨n - (t + 1), by omega⟩) :
    i = j ∧ π ^ (k - 1) = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hpow_last : (π ^ (k - 1)) (Fin.last n) = Fin.last n :=
    π.injective (by rw [perm_pow_sub_one_apply π hk1, hlast.2, hlast.1])
  have hpow2_last : (π ^ (k - 2)) (Fin.last n) = i.castSucc :=
    π.injective (by rw [show k - 2 = k - 1 - 1 by omega,
      perm_pow_sub_one_apply π (by omega : 1 ≤ k - 1), hpow_last, hi])
  have hpow_i : (π ^ (k - 1)) i.castSucc = i.castSucc := by
    rw [← hpow2_last, perm_pow_comm, hpow_last]
  have hpow_j : (π ^ (k - 1)) j.castSucc = i.castSucc :=
    π.injective (by rw [perm_pow_sub_one_apply π hk1, hj, hi])
  have hij : i = j := Fin.castSucc_inj.mp ((π ^ (k - 1)).injective (hpow_i.trans hpow_j.symm))
  refine ⟨hij, ?_⟩
  subst hij
  have hpos := zero_lt_last_of_fin i
  have hπL := strictMono_le_of_descentCount_le_one hπ (by rw [hi, hi']; exact hpos)
  have hπR := strictMono_ge_of_descentCount_le_one hπ (by rw [hi, hi']; exact hpos)
  have hpowL := strictMono_le_of_descentCount_le_one hpow (by rw [hj, hj']; exact hpos)
  have hpowR := strictMono_ge_of_descentCount_le_one hpow (by rw [hj, hj']; exact hpos)
  have hfix : ∀ r : ℕ, r ≤ n → (π ^ (k - 1)) ⟨n - r, by omega⟩ = ⟨n - r, by omega⟩ := by
    intro r hr
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      rcases eq_or_ne r 0 with rfl | hr0
      · exact hpow_last
      · by_cases hrt : r ≤ t
        · have ⟨h1, h2⟩ := hℓ r (by omega) hrt
          calc (π ^ (k - 1)) ⟨n - r, by omega⟩ = (π ^ (k - 1)) (π ⟨i.val - r, by omega⟩) := by
                rw [h1]
            _ = (π ^ k) ⟨i.val - r, by omega⟩ := pow_sub_one_perm_apply π hk1 _
            _ = ⟨n - r, by omega⟩ := h2
        · by_cases hr1 : r = t + 1
          · subst hr1
            calc (π ^ (k - 1)) ⟨n - (t + 1), by omega⟩ = (π ^ (k - 1)) (π (Fin.last n)) := by
                  rw [hlast.1]
              _ = (π ^ k) (Fin.last n) := pow_sub_one_perm_apply π hk1 _
              _ = ⟨n - (t + 1), by omega⟩ := hlast.2
          · have hgt : t + 1 < r := by omega
            set v : Fin (n + 1) := ⟨n - r, by omega⟩
            have hih_gt : ∀ w : Fin (n + 1), v < w → (π ^ (k - 1)) w = w := fun w hw ↦ by
              have hwv : n - r < w.val := hw
              have heq : (⟨n - (n - w.val), by omega⟩ : Fin (n + 1)) = w := by ext; dsimp; omega
              simpa [heq] using ih (n - w.val) (by omega) (by omega)
            have heq_pow : ∀ z : Fin (n + 1), v < (π ^ k) z → π z = (π ^ k) z := fun z hz ↦ by
              have hfixz := hih_gt ((π ^ k) z) hz
              rw [← pow_sub_one_perm_apply π hk1] at hfixz ⊢
              exact (π ^ (k - 1)).injective hfixz.symm
            have heq_pi : ∀ z : Fin (n + 1), v < π z → (π ^ k) z = π z := fun z hz ↦ by
              rw [← pow_sub_one_perm_apply π hk1]; exact hih_gt (π z) hz
            have hv_last : v < π (Fin.last n) := hlast.1 ▸ Fin.lt_def.mpr (by dsimp [v]; omega)
            have hv_pow_last : v < (π ^ k) (Fin.last n) :=
              hlast.2 ▸ Fin.lt_def.mpr (by dsimp [v]; omega)
            let x := π⁻¹ v
            let y := (π ^ k)⁻¹ v
            have hx : π x = v := π.apply_symm_apply v
            have hy : (π ^ k) y = v := (π ^ k).apply_symm_apply v
            by_cases hxR : i.succ ≤ x
            · have hx_lt : x < Fin.last n :=
                lt_of_le_of_ne (Fin.le_last x) fun h ↦ hv_last.ne' (h ▸ hx)
              let x₂ : Fin (n + 1) := ⟨x.val + 1, by omega⟩
              have hxx₂ : x < x₂ := Fin.lt_def.mpr (by dsimp [x₂]; omega)
              have hv_x₂ : v < π x₂ := hx ▸ hπR hxR (hxR.trans hxx₂.le) hxx₂
              have hval := val_le_of_strictMono_ge hπR (hxR.trans hxx₂.le) (Fin.le_last x₂)
              rw [hlast.1] at hval
              have hvx : v < x := by
                have : n - r < (π x₂).val := hv_x₂
                have hx₂val : x₂.val = x.val + 1 := rfl
                change n - r < x.val; rw [hx₂val] at hval; dsimp at hval; omega
              rw [← hx, pow_sub_one_perm_apply π hk1, ← perm_pow_sub_one_apply π hk1, hih_gt x hvx]
            · by_cases hyR : i.succ ≤ y
              · have hy_lt : y < Fin.last n :=
                  lt_of_le_of_ne (Fin.le_last y) fun h ↦ hv_pow_last.ne' (h ▸ hy)
                let y₂ : Fin (n + 1) := ⟨y.val + 1, by omega⟩
                have hyy₂ : y < y₂ := Fin.lt_def.mpr (by dsimp [y₂]; omega)
                have hv_y₂ : v < π y₂ := by
                  have hlt := hy ▸ hpowR hyR (hyR.trans hyy₂.le) hyy₂
                  rw [heq_pow y₂ hlt]; exact hlt
                have hval := val_le_of_strictMono_ge hπR (hyR.trans hyy₂.le) (Fin.le_last y₂)
                rw [hlast.1] at hval
                have hvy : v < y := by
                  have : n - r < (π y₂).val := hv_y₂
                  have hy₂val : y₂.val = y.val + 1 := rfl
                  change n - r < y.val; rw [hy₂val] at hval; dsimp at hval; omega
                rw [← hy, perm_pow_comm, hih_gt y hvy]
              · have hxL : x ≤ i.castSucc := Fin.le_castSucc_iff.mpr (not_le.mp hxR)
                have hyL : y ≤ i.castSucc := Fin.le_castSucc_iff.mpr (not_le.mp hyR)
                have hxy : x = y := by
                  rcases lt_trichotomy x y with hlt | heq | hgt
                  · have hv_lt : v < π y := hx ▸ hπL hxL hyL hlt
                    exact absurd hv_lt ((hy ▸ heq_pi y hv_lt) ▸ lt_irrefl v)
                  · exact heq
                  · have hv_lt : v < (π ^ k) x := hy ▸ hpowL hyL hxL hgt
                    exact absurd hv_lt ((hx ▸ heq_pow x hv_lt).symm ▸ lt_irrefl v)
                calc (π ^ (k - 1)) v = (π ^ (k - 1)) (π x) := by rw [hx]
                  _ = (π ^ k) x := pow_sub_one_perm_apply π hk1 x
                  _ = (π ^ k) y := by rw [hxy]
                  _ = v := hy
  refine Equiv.ext fun w ↦ ?_
  have heq : (⟨n - (n - w.val), by omega⟩ : Fin (n + 1)) = w := by ext; dsimp; omega
  simpa [heq] using hfix (n - w.val) (Nat.sub_le n w.val)

/-! ### Claim (`\label{claim:pi^knot1n}`) -/

private lemma pow_last_eq_last_of_pow_zero_eq_zero {n k : ℕ} (hk : 3 ≤ k)
    (π : Perm (Fin (n + 1)))
    {i : Fin n} (hi : π i.castSucc = Fin.last n) (hi' : π i.succ = 0)
    (hpow : (π ^ k).descentCount = 1) (hσ0 : (π ^ k) 0 = 0) :
    (π ^ k) (Fin.last n) = Fin.last n := by
  have hk1 : 1 ≤ k := by omega
  by_contra hσlast
  let σ := π ^ k
  have hσ_succ_i : σ i.succ = i.succ := by
    have hpow_0 : (π ^ (k - 1)) 0 = i.succ :=
      π.injective (by rw [perm_pow_sub_one_apply π hk1, hi', hσ0])
    rw [← hpow_0, perm_pow_comm, hσ0]
  let a := σ⁻¹ (Fin.last n)
  have ha : σ a = Fin.last n := σ.apply_symm_apply _
  let j' : Fin n := a.castPred fun h ↦ hσlast (h ▸ ha)
  have ha' : σ j'.castSucc = Fin.last n := by simpa [j', Fin.castSucc_castPred] using ha
  have hj'_desc : σ j'.succ < σ j'.castSucc := by
    rw [ha']
    exact lt_of_le_of_ne (Fin.le_last _) fun h ↦
      Fin.castSucc_lt_succ.ne' (σ.injective (h.trans ha'.symm))
  have hσL := strictMono_le_of_descentCount_le_one hpow.le hj'_desc
  have hσR := strictMono_ge_of_descentCount_le_one hpow.le hj'_desc
  rcases le_or_gt i.succ j'.castSucc with hij | hji
  · have h1 := val_le_of_strictMono_le hσL i.castSucc_lt_succ.le hij
    have h2 := val_le_of_strictMono_le hσL (Fin.zero_le i.castSucc)
      (i.castSucc_lt_succ.le.trans hij)
    rw [hσ_succ_i] at h1; rw [hσ0] at h2
    have hσ_i : σ i.castSucc = i.castSucc := by
      ext
      have h0v : (0 : Fin (n + 1)).val = 0 := rfl
      have hfin1 : i.succ.val = i.castSucc.val + 1 := rfl
      rw [h0v] at h2
      change ((π ^ k) i.castSucc).val = i.castSucc.val
      omega
    have h1' : (π ^ (k - 1)) (Fin.last n) = i.castSucc := by
      rw [← hi, pow_sub_one_perm_apply π hk1]; exact hσ_i
    have h2' : (π ^ (k - 1)) j'.castSucc = i.castSucc :=
      π.injective (by rw [perm_pow_sub_one_apply π hk1, ha', hi])
    exact Fin.castSucc_ne_last j' ((π ^ (k - 1)).injective (h2'.trans h1'.symm))
  · have hval := val_le_of_strictMono_ge hσR (Fin.castSucc_lt_iff_succ_le.mp hji)
      (Fin.le_last i.succ)
    rw [hσ_succ_i] at hval
    have hlast_ge : Fin.last n ≤ σ (Fin.last n) := by
      rw [Fin.le_def]
      have hfin : (Fin.last n).val = n := rfl
      have hle : i.succ.val ≤ n := Fin.is_le _
      rw [hfin] at hval ⊢
      change n ≤ ((π ^ k) (Fin.last n)).val
      omega
    exact hσlast (le_antisymm (Fin.le_last _) hlast_ge)

private lemma pow_zero_eq_zero_iff_pow_last_eq_last {n k : ℕ} (hk : 3 ≤ k)
    (π : Perm (Fin (n + 1))) (hπ : π.descentCount ≤ 1)
    (h0 : π 0 ≠ 0) (hlast : π (Fin.last n) ≠ Fin.last n)
    (hpow : (π ^ k).descentCount = 1) :
    (π ^ k) 0 = 0 ↔ (π ^ k) (Fin.last n) = Fin.last n := by
  obtain ⟨i, ⟨hi, hi'⟩, _⟩ := existsUnique_descent_of_grassmannian_ne hπ h0 hlast
  constructor
  · exact pow_last_eq_last_of_pow_zero_eq_zero hk π hi hi' hpow
  · intro hσlast
    let π' := revConj π
    have hpow' : (π' ^ k).descentCount = 1 := by
      rw [revConj_pow, descentCount_revConj]; exact hpow
    have hσ0' : (π' ^ k) 0 = 0 := by simp [π', revConj_pow, revConj_apply, hσlast]
    have hres := pow_last_eq_last_of_pow_zero_eq_zero hk π'
      (revConj_castSucc_rev hi') (revConj_succ_rev hi) hpow' hσ0'
    simpa [π', revConj_pow, revConj_apply] using congrArg Fin.rev hres

private lemma pow_eq_one_of_descent_lt {n k : ℕ} (hk1 : 1 ≤ k) (π : Perm (Fin (n + 1)))
    (hπ : π.descentCount ≤ 1) (h0 : π 0 ≠ 0)
    (hσ0 : (π ^ k) 0 = 0) (hσlast : (π ^ k) (Fin.last n) = Fin.last n)
    {i d : Fin n} (hi : π i.castSucc = Fin.last n) (hi' : π i.succ = 0)
    (hσ1 : (π ^ k).descentCount ≤ 1) (hd : (π ^ k) d.succ < (π ^ k) d.castSucc)
    (hdi : d < i) :
    π ^ k = 1 := by
  let σ := π ^ k
  have hσR := strictMono_ge_of_descentCount_le_one hσ1 hd
  have hσ_succ_i : σ i.succ = i.succ := by
    have h1 : (π ^ (k - 1)) 0 = i.succ :=
      π.injective (by rw [perm_pow_sub_one_apply π hk1, hi', hσ0])
    rw [← h1, perm_pow_comm, hσ0]
  have hdi_succ : d.succ ≤ i.succ := Fin.succ_le_succ_iff.mpr hdi.le
  have hfix_R : ∀ y : Fin (n + 1), i.succ ≤ y → σ y = y := fun y hy ↦ by
    have h1 := val_le_of_strictMono_ge hσR hdi_succ hy
    have h2 := val_le_of_strictMono_ge hσR (hdi_succ.trans hy) (Fin.le_last y)
    rw [hσ_succ_i] at h1; rw [hσlast] at h2
    have hfin : (Fin.last n).val = n := rfl
    have hy1 : i.succ.val ≤ y.val := hy
    have hy2 : y.val ≤ n := Fin.is_le y
    rw [hfin] at h2
    ext; change ((π ^ k) y).val = y.val; omega
  have hπL := strictMono_le_of_descentCount_le_one hπ (by rw [hi, hi']; exact zero_lt_last_of_fin i)
  have hilt : i.val < n := i.isLt
  have hfix_L : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ i.val), σ ⟨ℓ, by omega⟩ = ⟨ℓ, by omega⟩ := by
    intro ℓ hℓ
    induction ℓ using Nat.strong_induction_on with
    | ind ℓ ih =>
      let w : Fin (n + 1) := ⟨ℓ, by omega⟩
      let x := π⁻¹ w
      have hx : π x = w := π.apply_symm_apply w
      have hσx : σ x = x := by
        rcases le_or_gt x i.castSucc with hxL | hxR
        · have h1 := val_le_of_strictMono_le hπL (Fin.zero_le x) hxL
          have h0v : (0 : Fin (n + 1)).val = 0 := rfl
          have hwv : w.val = ℓ := rfl
          have hπ0_pos : 1 ≤ (π 0).val := Fin.pos_of_ne_zero h0
          have hx_lt : x.val < ℓ := by
            rw [h0v] at h1; rw [← hwv, ← hx]; omega
          have heqx : (⟨x.val, by omega⟩ : Fin (n + 1)) = x := Fin.ext rfl
          simpa [heqx] using ih x.val hx_lt (hx_lt.le.trans hℓ)
        · exact hfix_R x (Fin.castSucc_lt_iff_succ_le.mp hxR)
      calc σ w = (π ^ k) (π x) := by rw [hx]
        _ = π ((π ^ k) x) := by rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply]
        _ = π x := by rw [hσx]
        _ = w := hx
  refine Equiv.ext fun x ↦ ?_
  rcases le_or_gt x i.castSucc with hxL | hxR
  · have heqx : (⟨x.val, by omega⟩ : Fin (n + 1)) = x := Fin.ext rfl
    simpa [heqx] using hfix_L x.val hxL
  · exact hfix_R x (Fin.castSucc_lt_iff_succ_le.mp hxR)

/-- If `k ≥ 3` and `π : Equiv.Perm (Fin (n + 1))` is Grassmannian with `π 0 ≠ 0`,
`π (Fin.last n) ≠ Fin.last n`, and `(π ^ k).descentCount = 1`, then `(π ^ k) 0 ≠ 0` and
`(π ^ k) (Fin.last n) ≠ Fin.last n`. -/
theorem pow_zero_ne_and_pow_last_ne {n k : ℕ} (hk : 3 ≤ k)
    (π : Perm (Fin (n + 1))) (hπ : π.descentCount ≤ 1)
    (h0 : π 0 ≠ 0) (hlast : π (Fin.last n) ≠ Fin.last n)
    (hpow : (π ^ k).descentCount = 1) :
    (π ^ k) 0 ≠ 0 ∧ (π ^ k) (Fin.last n) ≠ Fin.last n := by
  have hk1 : 1 ≤ k := by omega
  have hiff := pow_zero_eq_zero_iff_pow_last_eq_last hk π hπ h0 hlast hpow
  suffices hne : (π ^ k) 0 ≠ 0 by exact ⟨hne, fun h ↦ hne (hiff.mpr h)⟩
  intro hσ0
  have hσlast : (π ^ k) (Fin.last n) = Fin.last n := hiff.mp hσ0
  obtain ⟨i, ⟨hi, hi'⟩, _⟩ := existsUnique_descent_of_grassmannian_ne hπ h0 hlast
  have hσ_i : (π ^ k) i.castSucc = i.castSucc := by
    have h1 : (π ^ (k - 1)) (Fin.last n) = i.castSucc :=
      π.injective (by rw [perm_pow_sub_one_apply π hk1, hσlast, hi])
    rw [← h1, perm_pow_comm, hσlast]
  have hσ_succ_i : (π ^ k) i.succ = i.succ := by
    have h1 : (π ^ (k - 1)) 0 = i.succ :=
      π.injective (by rw [perm_pow_sub_one_apply π hk1, hσ0, hi'])
    rw [← h1, perm_pow_comm, hσ0]
  obtain ⟨d, hd_mem⟩ := Finset.card_pos.mp (by
    rw [← Perm.descentCount_succ_eq_card_filter, hpow]; exact Nat.one_pos)
  have hd : (π ^ k) d.succ < (π ^ k) d.castSucc := (Finset.mem_filter.mp hd_mem).2
  have hdi : d ≠ i := fun heq ↦ by
    rw [heq, hσ_succ_i, hσ_i] at hd
    exact absurd hd (not_lt_of_gt i.castSucc_lt_succ)
  have hone : π ^ k = 1 := by
    rcases lt_or_gt_of_ne hdi with hlt | hgt
    · exact pow_eq_one_of_descent_lt hk1 π hπ h0 hσ0 hσlast hi hi' hpow.le hd hlt
    · let π' := revConj π
      have hπ' : π'.descentCount ≤ 1 := by rw [descentCount_revConj]; exact hπ
      have h0' : π' 0 ≠ 0 := fun h ↦
        hlast (by simpa [π', revConj_apply] using congrArg Fin.rev h)
      have hpow' : (π' ^ k).descentCount = 1 := by
        rw [revConj_pow, descentCount_revConj]; exact hpow
      have hσ0' : (π' ^ k) 0 = 0 := by simp [π', revConj_pow, revConj_apply, hσlast]
      have hσlast' : (π' ^ k) (Fin.last n) = Fin.last n := by
        simp [π', revConj_pow, revConj_apply, hσ0]
      have hd' : (π' ^ k) d.rev.succ < (π' ^ k) d.rev.castSucc := by
        simpa [π', revConj_pow, revConj_apply, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_lt_rev]
          using hd
      have hone' := pow_eq_one_of_descent_lt hk1 π' hπ' h0' hσ0' hσlast'
        (revConj_castSucc_rev hi') (revConj_succ_rev hi) hpow'.le hd' (Fin.rev_lt_rev.mpr hgt)
      exact revConj_eq_one_iff.mp (by simpa [π', revConj_pow] using hone')
  rw [hone, Perm.descentCount_perm_one] at hpow
  omega

/-! ### Theorem 1.3 (`\label{thr:twiceGrassmanian}`) -/

private lemma eq_or_last_of_prefix {n : ℕ} (τ : Perm (Fin (n + 1)))
    (hτ : τ.descentCount ≤ 1) {d : Fin n} (hd : τ d.castSucc = Fin.last n) (hd' : τ d.succ = 0)
    (t : ℕ) (ht : t < d.val)
    (hpref : ∀ ℓ : ℕ, ℓ ≤ t → τ ⟨d.val - ℓ, by omega⟩ = ⟨n - ℓ, by omega⟩) :
    let v : Fin (n + 1) := ⟨n - (t + 1), by omega⟩
    τ ⟨d.val - (t + 1), by omega⟩ = v ∨ τ (Fin.last n) = v := by
  intro v
  have hpos := zero_lt_last_of_fin d
  have hL := strictMono_le_of_descentCount_le_one hτ (by rw [hd, hd']; exact hpos)
  have hR := strictMono_ge_of_descentCount_le_one hτ (by rw [hd, hd']; exact hpos)
  let x := τ⁻¹ v
  have hx : τ x = v := τ.apply_symm_apply v
  rcases le_or_gt x d.castSucc with hxL | hxR
  · left
    let u : Fin (n + 1) := ⟨d.val - (t + 1), by omega⟩
    let w : Fin (n + 1) := ⟨d.val - t, by omega⟩
    have hwL : w ≤ d.castSucc := by change d.val - t ≤ d.val; omega
    have hxw_lt : x < w := by
      have hlt : τ x < τ w := by rw [hx, hpref t le_rfl]; exact Fin.lt_def.mpr (by dsimp [v]; omega)
      by_contra hle
      rcases (not_lt.mp hle).eq_or_lt with hweq | hgt
      · exact hlt.ne (congrArg τ hweq.symm)
      · exact hlt.not_gt (hL hwL hxL hgt)
    have hxu_le : x ≤ u := by
      change x.val ≤ d.val - (t + 1); have : x.val < d.val - t := hxw_lt; omega
    rcases hxu_le.eq_or_lt with heq | hxu_lt
    · exact (show u = ⟨d.val - (t + 1), by omega⟩ from rfl) ▸ heq ▸ hx
    · have huw : u < w := Fin.lt_def.mpr (by dsimp [u, w]; omega)
      have h1 : n - (t + 1) < (τ u).val := by
        rw [show n - (t + 1) = v.val from rfl, ← hx]
        exact hL hxL (huw.le.trans hwL) hxu_lt
      have h2 : (τ u).val < n - t := by
        rw [show n - t = (τ w).val from congrArg Fin.val (hpref t le_rfl).symm]
        exact hL (huw.le.trans hwL) hwL huw
      omega
  · right
    have hxR' := Fin.castSucc_lt_iff_succ_le.mp hxR
    by_contra hne_last
    have hx_lt : x < Fin.last n := lt_of_le_of_ne (Fin.le_last x) fun h ↦ hne_last (h ▸ hx)
    have hval_gt : n - (t + 1) < (τ (Fin.last n)).val := by
      rw [show n - (t + 1) = v.val from rfl, ← hx]
      exact hR hxR' (Fin.le_last _) hx_lt
    let ℓ := n - (τ (Fin.last n)).val
    have hpre := hpref ℓ (by omega)
    have heq_last : (⟨n - ℓ, by omega⟩ : Fin (n + 1)) = τ (Fin.last n) := by
      ext; dsimp [ℓ]; omega
    have hidx := congrArg Fin.val (τ.injective (hpre.trans heq_last))
    have hdlt : d.val < n := d.isLt
    dsimp at hidx; omega

private lemma twiceGrassmannian_of_le {n k : ℕ} (hk : 3 ≤ k)
    (π : Perm (Fin (n + 1))) (hπ : π.descentCount ≤ 1) (hpow : (π ^ k).descentCount = 1)
    {i j : Fin n} (hi : π i.castSucc = Fin.last n) (hi' : π i.succ = 0)
    (hj : (π ^ k) j.castSucc = Fin.last n) (hj' : (π ^ k) j.succ = 0)
    (hij : i ≤ j) (hne : π ^ (k - 1) ≠ 1) :
    ∃ s : Fin (n + 1), ∀ x : Fin (n + 1), π x = x + s := by
  have hk1 : 1 ≤ k := by omega
  have hpos := zero_lt_last_of_fin i
  have hπR := strictMono_ge_of_descentCount_le_one hπ (by rw [hi, hi']; exact hpos)
  have hpowL := strictMono_le_of_descentCount_le_one hpow.le (by rw [hj, hj']; exact hpos)
  have hpref : ∀ ℓ : ℕ, ℓ ≤ i.val →
      π ⟨i.val - ℓ, by omega⟩ = ⟨n - ℓ, by omega⟩ ∧
      (π ^ k) ⟨j.val - ℓ, by omega⟩ = ⟨n - ℓ, by omega⟩ := by
    intro ℓ hℓ
    induction ℓ using Nat.strong_induction_on with
    | ind ℓ ih =>
      rcases eq_or_ne ℓ 0 with rfl | hℓ0
      · exact ⟨hi, hj⟩
      · let t := ℓ - 1
        have ht_lt : t < i.val := by omega
        have ht1 : t + 1 = ℓ := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hℓ0)
        have hpre_π : ∀ m ≤ t, π ⟨i.val - m, by omega⟩ = ⟨n - m, by omega⟩ :=
          fun m hm ↦ (ih m (by omega) (by omega)).1
        have hpre_pow : ∀ m ≤ t, (π ^ k) ⟨j.val - m, by omega⟩ = ⟨n - m, by omega⟩ :=
          fun m hm ↦ (ih m (by omega) (by omega)).2
        have hdisj1 := eq_or_last_of_prefix π hπ hi hi' t ht_lt hpre_π
        have hdisj2 := eq_or_last_of_prefix (π ^ k) hpow.le hj hj' t (ht_lt.trans_le hij) hpre_pow
        simp only [ht1] at hdisj1 hdisj2
        rcases hdisj1 with hπu | hπlast <;> rcases hdisj2 with hpowu | hpowlast
        · exact ⟨hπu, hpowu⟩
        · exfalso
          let w : Fin (n + 1) := ⟨i.val - ℓ, by omega⟩
          have hpow_last : (π ^ (k - 1)) (Fin.last n) = w :=
            π.injective (by rw [perm_pow_sub_one_apply π hk1, hpowlast, ← hπu])
          have hpow_i : (π ^ k) i.castSucc = w := by
            rw [← pow_sub_one_perm_apply π hk1, hi, hpow_last]
          have hval := val_le_of_strictMono_le hpowL (Fin.zero_le i.castSucc) hij
          rw [hpow_i] at hval
          have hwval : w.val = i.val - ℓ := rfl
          have hfin : i.castSucc.val = i.val := rfl
          dsimp at hval; omega
        · exfalso
          let u : Fin (n + 1) := ⟨j.val - ℓ, by omega⟩
          have hpow_u : (π ^ (k - 1)) u = Fin.last n :=
            π.injective (by rw [perm_pow_sub_one_apply π hk1, hpowu, ← hπlast])
          have hπ_j : π j.castSucc = u :=
            (π ^ (k - 1)).injective (by rw [pow_sub_one_perm_apply π hk1, hj, hpow_u])
          have hj_ne_i : j ≠ i := fun h ↦ by
            subst h
            have h1 : (π j.castSucc).val = j.val - ℓ := by rw [hπ_j]
            have h2 : (π j.castSucc).val = n := by rw [hi]; rfl
            have hjlt : j.val < n := j.isLt; omega
          have hij_lt : i.succ ≤ j.castSucc := lt_of_le_of_ne hij hj_ne_i.symm
          have h1 : u.val < (π j.succ).val := by
            rw [← hπ_j]
            exact hπR hij_lt (hij_lt.trans j.castSucc_lt_succ.le) j.castSucc_lt_succ
          have h2 := val_le_of_strictMono_ge hπR (hij_lt.trans j.castSucc_lt_succ.le)
            (Fin.le_last j.succ)
          rw [hπlast] at h2
          have hjlt : j.val < n := j.isLt
          have hijv : i.val + 1 ≤ j.val := hij_lt
          have hπ_jsucc : π j.succ = ⟨j.val - t, by omega⟩ := by
            ext
            have hfin1 : (Fin.last n).val = n := rfl
            have hfin2 : j.succ.val = j.val + 1 := rfl
            have huval : u.val = j.val - ℓ := rfl
            rw [hfin1, hfin2] at h2; rw [huval] at h1
            dsimp [t] at *
            change (π j.succ).val = j.val - (ℓ - 1); omega
          have hpow_jt : (π ^ (k - 1)) ⟨j.val - t, by omega⟩ = 0 := by
            rw [← hπ_jsucc, pow_sub_one_perm_apply π hk1, hj']
          have hpowk_jt : (π ^ k) ⟨j.val - t, by omega⟩ = π 0 := by
            rw [← perm_pow_sub_one_apply π hk1, hpow_jt]
          rw [hpre_pow t le_rfl, ← hpre_π t le_rfl] at hpowk_jt
          have hval0 := congrArg Fin.val (π.injective hpowk_jt)
          dsimp at hval0; omega
        · exfalso
          exact hne (pow_sub_one_eq_one_of_grassmannian hk π i j hπ hpow.le hi hi' hj hj'
            t ht_lt.le (fun m _ hmt ↦ ⟨hpre_π m hmt, hpre_pow m hmt⟩)
            ⟨by simpa [ht1] using hπlast, by simpa [ht1] using hpowlast⟩).2
  let s : Fin (n + 1) := ⟨n - i.val, by omega⟩
  refine ⟨s, fun x ↦ ?_⟩
  have hilt : i.val < n := i.isLt
  rcases le_or_gt x i.castSucc with hxL | hxR
  · have hpre := (hpref (i.val - x.val) (Nat.sub_le _ _)).1
    have heqx : (⟨i.val - (i.val - x.val), by omega⟩ : Fin (n + 1)) = x :=
      Fin.ext (by dsimp; have : x.val ≤ i.val := hxL; omega)
    rw [heqx] at hpre; rw [hpre]; ext
    have hx_le : x.val ≤ i.val := hxL
    change n - (i.val - x.val) = (x.val + (n - i.val)) % (n + 1)
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hxR' := Fin.castSucc_lt_iff_succ_le.mp hxR
    have hlast_lt : (π (Fin.last n)).val < n - i.val := by
      by_contra hge
      let ℓ := n - (π (Fin.last n)).val
      have hpre := (hpref ℓ (by omega)).1
      have heqv : (⟨n - ℓ, by omega⟩ : Fin (n + 1)) = π (Fin.last n) :=
        Fin.ext (by dsimp [ℓ]; omega)
      have hidx := congrArg Fin.val (π.injective (hpre.trans heqv))
      dsimp at hidx; omega
    have h1 := val_le_of_strictMono_ge hπR le_rfl hxR'
    have h2 := val_le_of_strictMono_ge hπR hxR' (Fin.le_last x)
    rw [hi'] at h1
    have hle1 : i.val + 1 ≤ x.val := hxR'
    have hle2 : x.val ≤ n := Fin.is_le x
    have hfin1 : i.succ.val = i.val + 1 := rfl
    have hfin2 : (Fin.last n).val = n := rfl
    have hval_πx : (π x).val = x.val - (i.val + 1) := by rw [hfin1] at h1; rw [hfin2] at h2; omega
    ext
    change (π x).val = (x.val + (n - i.val)) % (n + 1)
    have hsum : x.val + (n - i.val) = (x.val - (i.val + 1)) + (n + 1) := by omega
    rw [hval_πx, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- **Theorem 1.3** (`\label{thr:twiceGrassmanian}`): if `k ≥ 3` and `π : Perm (Fin (n + 1))`
is a Grassmannian permutation (`π.descentCount ≤ 1`) satisfying `π 0 ≠ 0`,
`π (Fin.last n) ≠ Fin.last n`, and `(π ^ k).descentCount = 1`, then either `π` is a cyclic shift
`x ↦ x + s` or `π ^ (k - 1) = 1`. -/
theorem twiceGrassmannian {n k : ℕ} (hk : 3 ≤ k) (π : Perm (Fin (n + 1)))
    (hπ : π.descentCount ≤ 1) (h0 : π 0 ≠ 0) (hlast : π (Fin.last n) ≠ Fin.last n)
    (hpow : (π ^ k).descentCount = 1) :
    (∃ s : Fin (n + 1), ∀ x : Fin (n + 1), π x = x + s) ∨ π ^ (k - 1) = 1 := by
  by_cases hkeq : π ^ (k - 1) = 1
  · exact Or.inr hkeq
  · left
    have ⟨hpow0, hpowlast⟩ := pow_zero_ne_and_pow_last_ne hk π hπ h0 hlast hpow
    obtain ⟨i, ⟨hi, hi'⟩, _⟩ := existsUnique_descent_of_grassmannian_ne hπ h0 hlast
    obtain ⟨j, ⟨hj, hj'⟩, _⟩ := existsUnique_descent_of_grassmannian_ne hpow.le hpow0 hpowlast
    rcases le_or_gt i j with hij | hji
    · exact twiceGrassmannian_of_le hk π hπ hpow hi hi' hj hj' hij hkeq
    · let π' := revConj π
      have hπ' : π'.descentCount ≤ 1 := by rw [descentCount_revConj]; exact hπ
      have hpow' : (π' ^ k).descentCount = 1 := by
        rw [revConj_pow, descentCount_revConj]; exact hpow
      have hkeq' : π' ^ (k - 1) ≠ 1 := fun heq ↦
        hkeq (revConj_eq_one_iff.mp (by simpa [π', revConj_pow] using heq))
      have hj_rev : (π' ^ k) j.rev.castSucc = Fin.last n := by
        rw [revConj_pow]; exact revConj_castSucc_rev hj'
      have hj'_rev : (π' ^ k) j.rev.succ = 0 := by
        rw [revConj_pow]; exact revConj_succ_rev hj
      obtain ⟨s', hs'⟩ := twiceGrassmannian_of_le hk π' hπ' hpow'
        (revConj_castSucc_rev hi') (revConj_succ_rev hi) hj_rev hj'_rev
        (Fin.rev_le_rev.mpr hji.le) hkeq'
      exact ⟨-s', (revConj_eq_add_iff π s').mp hs'⟩

/-- Equivalent `finRotate` formulation of Theorem 1.3 (`\label{thr:twiceGrassmanian}`) on
`Fin (n + 1)`: under the same hypotheses, either `π = finRotate (n + 1) ^ s.val` for some
`s : Fin (n + 1)` or `π ^ (k - 1) = 1`. -/
theorem twiceGrassmannian_finRotate {n k : ℕ} (hk : 3 ≤ k) (π : Perm (Fin (n + 1)))
    (hπ : π.descentCount ≤ 1) (h0 : π 0 ≠ 0) (hlast : π (Fin.last n) ≠ Fin.last n)
    (hpow : (π ^ k).descentCount = 1) :
    (∃ s : Fin (n + 1), π = finRotate (n + 1) ^ s.val) ∨ π ^ (k - 1) = 1 := by
  rcases twiceGrassmannian hk π hπ h0 hlast hpow with ⟨s, hs⟩ | hpow1
  · refine Or.inl ⟨s, Equiv.ext fun x ↦ ?_⟩
    simpa [Perm.coe_pow, ← finCycle_eq_finRotate_iterate, finCycle_apply] using hs x
  · exact Or.inr hpow1

/-- Arbitrary-size (`1 ≤ n`) formulation of Theorem 1.3 (`\label{thr:twiceGrassmanian}`) on
`Equiv.Perm (Fin n)`. -/
theorem twiceGrassmannian_of_one_le {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (π : Perm (Fin n)) (hπ : π.descentCount ≤ 1)
    (h0 : π ⟨0, hn⟩ ≠ ⟨0, hn⟩)
    (hlast : π ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≠
      ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
    (hpow : (π ^ k).descentCount = 1) :
    (∃ s : Fin n, ∀ x : Fin n, π x = x + s) ∨ π ^ (k - 1) = 1 := by
  rcases n with _ | m
  · omega
  · exact twiceGrassmannian hk π hπ h0 hlast hpow

/-- Arbitrary-size (`1 ≤ n`) `finRotate` formulation of Theorem 1.3
(`\label{thr:twiceGrassmanian}`) on `Equiv.Perm (Fin n)`. -/
theorem twiceGrassmannian_finRotate_of_one_le {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (π : Perm (Fin n)) (hπ : π.descentCount ≤ 1)
    (h0 : π ⟨0, hn⟩ ≠ ⟨0, hn⟩)
    (hlast : π ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≠
      ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
    (hpow : (π ^ k).descentCount = 1) :
    (∃ s : Fin n, π = finRotate n ^ s.val) ∨ π ^ (k - 1) = 1 := by
  rcases n with _ | m
  · omega
  · exact twiceGrassmannian_finRotate hk π hπ h0 hlast hpow

end Papers.arxiv_2408_01211
