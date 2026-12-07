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
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Centralizer
import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Permutations Whose Powers Achieve Maximum Descent Count

Formalization of the characterization and enumeration of permutations $\pi \in \mathfrak{S}_n$
whose $k$-th power $\pi^k$ attains maximum descent count $n - 1$ (equivalently, equals
`Fin.revPerm`), together with the vanishing criterion modulo $2^{\nu_2(k) + 1}$.

## Main declarations

* `Papers.«arxiv-2408.01211».descentCount_eq_pred_iff_eq_revPerm`
* `Papers.«arxiv-2408.01211».sameValDivisors`, `sameValDivisors_def`, `mem_sameValDivisors_iff`
* `Papers.«arxiv-2408.01211».revPowerConfigs`, `revPowerConfigs_def`, `mem_revPowerConfigs_iff`
* `Papers.«arxiv-2408.01211».dvd_factorial_of_mem_revPowerConfigs`
* `Papers.«arxiv-2408.01211».card_pow_eq_revPerm_nat`, `card_pow_eq_revPerm`,
  `card_pow_descentCount_eq_pred_nat`, `card_pow_descentCount_eq_pred`
* `Papers.«arxiv-2408.01211».not_pow_padicValNat_dvd_half_iff`,
  `revPowerConfigs_eq_empty_of_not_dvd`, `revPowerConfigs_eq_empty_of_not_mod`,
  `card_pow_eq_revPerm_eq_zero_of_not_mod`, `card_pow_descentCount_eq_pred_eq_zero_of_not_mod`
* `Papers.«arxiv-2408.01211».card_pow_two_four_eq_two`, `card_pow_two_six_eq_zero`

## Source correspondence

- `main.tex` (`arXiv:2408.01211v2`, lines 109–125):
  - Maximum descent equivalence (line 109): `descentCount_eq_pred_iff_eq_revPerm`.
  - Sets `sameValDivisors` and $S_k(n)$ (line 110): `sameValDivisors`, `revPowerConfigs`.
  - Theorem (lines 112–116): `card_pow_eq_revPerm`, `card_pow_eq_revPerm_nat`,
    `card_pow_descentCount_eq_pred`, `dvd_factorial_of_mem_revPowerConfigs`.
  - Vanishing remark (line 125): `not_pow_padicValNat_dvd_half_iff`,
    `revPowerConfigs_eq_empty_of_not_mod`, `card_pow_eq_revPerm_eq_zero_of_not_mod`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01211

open Equiv Equiv.Perm

/-! ### Maximum descents and the decreasing permutation -/

private lemma strictMono_perm_eq_one {n : ℕ} (τ : Perm (Fin n)) (hτ : StrictMono τ) : τ = 1 := by
  have hle : ∀ i : Fin n, i.val ≤ (τ i).val := by
    rcases n with _ | m
    · exact fun i ↦ Fin.elim0 i
    · refine Fin.induction (Nat.zero_le _) fun j ih ↦ ?_
      have hlt : (τ j.castSucc).val < (τ j.succ).val := hτ Fin.castSucc_lt_succ
      rw [Fin.val_castSucc] at ih; rw [Fin.val_succ]; omega
  have hsum : ∑ i : Fin n, (τ i).val = ∑ i : Fin n, i.val := Equiv.sum_comp τ Fin.val
  have heq : ∀ i : Fin n, (τ i).val = i.val := by
    by_contra hne; push Not at hne; obtain ⟨i₀, hi₀⟩ := hne
    have hslt : ∑ i : Fin n, i.val < ∑ i : Fin n, (τ i).val := Finset.sum_lt_sum
      (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hle i₀) hi₀.symm⟩
    omega
  exact Perm.ext fun i ↦ Fin.ext (heq i)

/-- A permutation `σ : Equiv.Perm (Fin n)` has `n - 1` descents if and only if it equals
`Fin.revPerm`. (For `n = 0`, both conditions hold vacuously on the unique permutation of
`Fin 0`.) -/
theorem descentCount_eq_pred_iff_eq_revPerm {n : ℕ} (σ : Perm (Fin n)) :
    σ.descentCount = n - 1 ↔ σ = Fin.revPerm := by
  rcases n with _ | m
  · simp [Subsingleton.elim σ Fin.revPerm]
  · have hrev_sq : (Fin.revPerm : Perm (Fin (m + 1))) * Fin.revPerm = 1 := by ext i; simp
    constructor
    · intro hdes
      have hadd := σ.descentCount_mul_revPerm_add
      have h0 : (σ * Fin.revPerm).descentCount = 0 := by omega
      rw [descentCount_succ_eq_card_filter, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at h0
      have hmono : StrictMono (σ * (Fin.revPerm : Perm (Fin (m + 1)))) := by
        rw [Fin.strictMono_iff_lt_succ]
        exact fun j ↦ lt_of_le_of_ne (not_lt.mp (h0 (Finset.mem_univ j))) fun heq ↦
          Fin.castSucc_lt_succ.ne ((σ * (Fin.revPerm : Perm (Fin (m + 1)))).injective heq)
      have h1 : σ * Fin.revPerm = 1 := strictMono_perm_eq_one _ hmono
      rw [← mul_one σ, ← hrev_sq, ← mul_assoc, h1, one_mul]
    · rintro rfl
      have hrev := (Fin.revPerm : Perm (Fin (m + 1))).descentCount_mul_revPerm_add
      rw [hrev_sq, descentCount_perm_one, zero_add] at hrev; exact hrev

/-! ### Divisors with equal 2-adic valuation and configuration spaces -/

/-- The finset of positive divisors `d` of `k` having the same `2`-adic valuation as `k`. -/
def sameValDivisors (k : ℕ) : Finset ℕ :=
  k.divisors.filter fun d ↦ padicValNat 2 d = padicValNat 2 k

/-- Definitional expansion of `sameValDivisors`. -/
theorem sameValDivisors_def (k : ℕ) :
    sameValDivisors k = k.divisors.filter fun d ↦ padicValNat 2 d = padicValNat 2 k := rfl

/-- For `1 ≤ k`, a natural number `d` belongs to `sameValDivisors k` if and only if `d ∣ k` and
`¬ 2 * d ∣ k`. -/
@[simp]
theorem mem_sameValDivisors_iff {k d : ℕ} (hk : 1 ≤ k) :
    d ∈ sameValDivisors k ↔ d ∣ k ∧ ¬ 2 * d ∣ k := by
  have hk0 : k ≠ 0 := by omega
  rw [sameValDivisors_def, Finset.mem_filter, Nat.mem_divisors, and_iff_left hk0]
  refine ⟨fun ⟨⟨q, hq⟩, hval⟩ ↦ ⟨⟨q, hq⟩, fun ⟨r, hr⟩ ↦ ?_⟩, fun ⟨⟨q, hq⟩, hndvd⟩ ↦ ⟨⟨q, hq⟩, ?_⟩⟩
  · have hd0 : d ≠ 0 := fun h ↦ hk0 (by rw [h, zero_mul] at hq; exact hq)
    have hq2 : q = 2 * r := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) (by linarith)
    have hr0 : r ≠ 0 := fun h ↦ hk0 (by rw [hq2, h, mul_zero, mul_zero] at hq; exact hq)
    have h1 : padicValNat 2 k = padicValNat 2 (d * r) + 1 := by
      simp only [Nat.padicValNat_def]; rw [show k = 2 * (d * r) by linarith]
      exact multiplicity_base_mul (by omega) (Nat.mul_ne_zero hd0 hr0)
    have h2 : padicValNat 2 (d * r) = padicValNat 2 d + padicValNat 2 r := by
      simp only [Nat.padicValNat_def]; exact @Nat.multiplicity_mul 2 d r ⟨Nat.prime_two⟩ hd0 hr0
    omega
  · have hd0 : d ≠ 0 := fun h ↦ hk0 (by rw [h, zero_mul] at hq; exact hq)
    have hq0 : q ≠ 0 := fun h ↦ hk0 (by rw [h, mul_zero] at hq; exact hq)
    have hvalq : padicValNat 2 q = 0 := by
      rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
      exact Or.inr (Or.inr fun ⟨r, hr⟩ ↦ hndvd ⟨r, by rw [hq, hr]; ring⟩)
    have hmul : padicValNat 2 k = padicValNat 2 d + padicValNat 2 q := by
      rw [hq, Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
      exact @Nat.multiplicity_mul 2 d q ⟨Nat.prime_two⟩ hd0 hq0
    omega

private lemma one_le_of_mem_sameValDivisors {k d : ℕ} (hd : d ∈ sameValDivisors k) : 1 ≤ d := by
  rw [sameValDivisors_def, Finset.mem_filter, Nat.mem_divisors] at hd
  exact Nat.pos_of_ne_zero fun h ↦ hd.1.2 (by rw [h, zero_dvd_iff] at hd; exact hd.1.1)

private lemma dvd_of_mem_sameValDivisors {k d : ℕ} (hd : d ∈ sameValDivisors k) : d ∣ k := by
  rw [sameValDivisors_def, Finset.mem_filter, Nat.mem_divisors] at hd; exact hd.1.1

private lemma pow_padicValNat_dvd_of_mem_sameValDivisors {k d : ℕ}
    (hd : d ∈ sameValDivisors k) : 2 ^ padicValNat 2 k ∣ d := by
  rw [sameValDivisors_def, Finset.mem_filter] at hd
  rw [← hd.2, Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 d

/-- The finite set $S_k(n)$ of multiplicity assignments `a : sameValDivisors k → ℕ` satisfying
$\sum_{d} a(d) \cdot d = \lfloor n / 2 \rfloor$. -/
def revPowerConfigs (k n : ℕ) : Finset (sameValDivisors k → ℕ) :=
  (Fintype.piFinset fun _ : sameValDivisors k ↦ Finset.range (n / 2 + 1)).filter
    fun a ↦ ∑ d : sameValDivisors k, a d * d.1 = n / 2

/-- Definitional expansion of `revPowerConfigs`. -/
theorem revPowerConfigs_def (k n : ℕ) :
    revPowerConfigs k n =
      (Fintype.piFinset fun _ : sameValDivisors k ↦ Finset.range (n / 2 + 1)).filter
        fun a ↦ ∑ d : sameValDivisors k, a d * d.1 = n / 2 := rfl

/-- A multiplicity function `a : sameValDivisors k → ℕ` belongs to `revPowerConfigs k n` if and
only if $\sum_d a(d) \cdot d = \lfloor n / 2 \rfloor$. -/
theorem mem_revPowerConfigs_iff {k n : ℕ} {a : sameValDivisors k → ℕ} :
    a ∈ revPowerConfigs k n ↔ ∑ d : sameValDivisors k, a d * d.1 = n / 2 := by
  rw [revPowerConfigs_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun d ↦ ?_, hsum⟩⟩
  rw [Finset.mem_range]
  have hle1 : a d ≤ a d * d.1 := Nat.le_mul_of_pos_right (a d) (one_le_of_mem_sameValDivisors d.2)
  have hle2 : a d * d.1 ≤ ∑ x : sameValDivisors k, a x * x.1 :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le (a x * x.1)) (Finset.mem_univ d)
  omega

/-! ### Pair decomposition of `Fin n` under `Fin.revPerm` -/

private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b; exacts [Or.inl rfl, Or.inr rfl]

private def pairEquiv (n : ℕ) : Fin n ≃ (Fin (n / 2) × ZMod 2) ⊕ Fin (n % 2) where
  toFun x :=
    if hx : x.val < n / 2 then Sum.inl (⟨x.val, hx⟩, 0)
    else if hx' : x.rev.val < n / 2 then Sum.inl (⟨x.rev.val, hx'⟩, 1)
    else Sum.inr ⟨0, by rw [Fin.val_rev] at hx'; omega⟩
  invFun := Sum.elim
    (fun p ↦ if p.2 = 0 then ⟨p.1.val, by omega⟩ else (⟨p.1.val, by omega⟩ : Fin n).rev)
    (fun z ↦ ⟨n / 2, by have := z.isLt; omega⟩)
  left_inv x := by
    dsimp only; by_cases hx : x.val < n / 2
    · simp [hx]
    · by_cases hx' : x.rev.val < n / 2
      · rw [dite_eq_right hx, dite_eq_left hx', Sum.elim_inl, ite_eq_right one_ne_zero]
        exact Fin.ext (by rw [Fin.val_rev]; dsimp; omega)
      · rw [dite_eq_right hx, dite_eq_right hx', Sum.elim_inr]
        exact Fin.ext (by rw [Fin.val_rev] at hx'; dsimp; omega)
  right_inv q := by
    rcases q with ⟨i, b⟩ | z
    · rcases zmod2_cases b with rfl | rfl
      · simp [i.isLt]
      · have hi := i.isLt; let y : Fin n := (⟨i.val, by omega⟩ : Fin n).rev
        have hnot : ¬ y.val < n / 2 := by simp [y, Fin.val_rev]; omega
        have hlt : y.rev.val < n / 2 := by simp [y, hi]
        dsimp only [Sum.elim_inl]; rw [ite_eq_right one_ne_zero]
        change (if h : y.val < n / 2 then _ else if h' : y.rev.val < n / 2 then _ else _) =
          Sum.inl (i, 1)
        rw [dite_eq_right hnot, dite_eq_left hlt]
        exact congrArg Sum.inl (Prod.ext (Fin.ext (by simp)) rfl)
    · have hz := z.isLt
      have hnot : ¬ (⟨n / 2, by omega⟩ : Fin n).val < n / 2 := Nat.lt_irrefl _
      have hnot' : ¬ (⟨n / 2, by omega⟩ : Fin n).rev.val < n / 2 := by
        rw [Fin.val_rev]; dsimp; omega
      dsimp only [Sum.elim_inr]
      change (if h : _ then _ else if h' : _ then _ else _) = Sum.inr z
      rw [dite_eq_right hnot, dite_eq_right hnot']; exact congrArg Sum.inr (Fin.ext (by omega))

private def pairFlip (m : ℕ) : Perm (Fin m × ZMod 2) :=
  Equiv.prodCongrRight fun _ ↦ Equiv.addRight (1 : ZMod 2)

@[simp]
private lemma pairFlip_apply {m : ℕ} (i : Fin m) (b : ZMod 2) :
    pairFlip m (i, b) = (i, b + 1) := rfl

private lemma pairFlip_fst {m : ℕ} (p : Fin m × ZMod 2) : (pairFlip m p).1 = p.1 := rfl
private lemma pairFlip_snd {m : ℕ} (p : Fin m × ZMod 2) : (pairFlip m p).2 = p.2 + 1 := rfl

private lemma pairFlip_ne {m : ℕ} (p : Fin m × ZMod 2) : pairFlip m p ≠ p := by
  intro h; have h2 := congrArg Prod.snd h; rw [pairFlip_snd] at h2
  rcases zmod2_cases p.2 with hp | hp <;> rw [hp] at h2 <;> revert h2 <;> decide

private lemma pairEquiv_rev (n : ℕ) (x : Fin n) :
    pairEquiv n x.rev = Perm.sumCongr (pairFlip (n / 2)) 1 (pairEquiv n x) := by
  by_cases hx : x.val < n / 2
  · have h1 : ¬ x.rev.val < n / 2 := by rw [Fin.val_rev]; omega
    have h2 : x.rev.rev.val < n / 2 := by simpa using hx
    change (if h : x.rev.val < n / 2 then _ else if h' : x.rev.rev.val < n / 2 then _ else _) =
      Perm.sumCongr (pairFlip (n / 2)) 1 (if h : x.val < n / 2 then _ else _)
    rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left hx, Perm.sumCongr_apply, Sum.map_inl,
      pairFlip_apply, zero_add]
    exact congrArg Sum.inl (Prod.ext (Fin.ext (by simp)) rfl)
  · by_cases hx' : x.rev.val < n / 2
    · change (if h : x.rev.val < n / 2 then _ else _) =
        Perm.sumCongr (pairFlip (n / 2)) 1 (if h : x.val < n / 2 then _ else
          if h' : x.rev.val < n / 2 then _ else _)
      rw [dite_eq_left hx', dite_eq_right hx, dite_eq_left hx', Perm.sumCongr_apply, Sum.map_inl,
        pairFlip_apply]
      exact congrArg Sum.inl (Prod.ext rfl (show (0 : ZMod 2) = 1 + 1 by decide))
    · have h2 : ¬ x.rev.rev.val < n / 2 := by simpa using hx
      change (if h : x.rev.val < n / 2 then _ else if h' : x.rev.rev.val < n / 2 then _ else _) =
        Perm.sumCongr (pairFlip (n / 2)) 1 (if h : x.val < n / 2 then _ else
          if h' : x.rev.val < n / 2 then _ else _)
      rw [dite_eq_right hx', dite_eq_right h2, dite_eq_right hx, dite_eq_right hx',
        Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply]

private lemma pairEquiv_permCongr_revPerm (n : ℕ) :
    (pairEquiv n).permCongr (Fin.revPerm : Perm (Fin n)) =
      Perm.sumCongr (pairFlip (n / 2)) 1 :=
  Perm.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := (pairEquiv n).surjective q
    simpa [Equiv.permCongr_apply, Fin.revPerm_apply] using pairEquiv_rev n x

private lemma card_pow_eq_revPerm_eq_card_lifted (k n : ℕ) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦ π ^ k = Fin.revPerm).card =
      (Finset.univ.filter fun σ : Perm (Fin (n / 2) × ZMod 2) ↦
        σ ^ k = pairFlip (n / 2)).card := by
  let m := n / 2; let J : Perm ((Fin m × ZMod 2) ⊕ Fin (n % 2)) := Perm.sumCongr (pairFlip m) 1
  have h1 : (Finset.univ.filter fun π : Perm (Fin n) ↦ π ^ k = Fin.revPerm).card =
      (Finset.univ.filter fun τ : Perm ((Fin m × ZMod 2) ⊕ Fin (n % 2)) ↦ τ ^ k = J).card := by
    refine Finset.card_bij (fun π _ ↦ (pairEquiv n).permCongrHom π) ?_
      (fun _ _ _ _ h ↦ (pairEquiv n).permCongrHom.injective h) ?_
    · intro π hπ; rw [Finset.mem_filter] at hπ ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      rw [← map_pow, Equiv.permCongrHom_coe, hπ.2, pairEquiv_permCongr_revPerm n]
    · intro τ hτ; rw [Finset.mem_filter] at hτ
      refine ⟨(pairEquiv n).permCongrHom.symm τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (pairEquiv n).permCongrHom.apply_symm_apply τ⟩
      apply (pairEquiv n).permCongrHom.injective
      rw [← map_pow, (pairEquiv n).permCongrHom.apply_symm_apply, hτ.2,
        Equiv.permCongrHom_coe, pairEquiv_permCongr_revPerm n]
  rw [h1]
  refine (Finset.card_bij (fun σ _ ↦ Perm.sumCongr σ (1 : Perm (Fin (n % 2)))) ?_ ?_ ?_).symm
  · intro σ hσ; rw [Finset.mem_filter] at hσ ⊢
    exact ⟨Finset.mem_univ _, by rw [sumCongr_pow, hσ.2, one_pow]⟩
  · intro σ₁ _ σ₂ _ h; exact Perm.ext fun p ↦ @Sum.inl.inj _ (Fin (n % 2)) _ _
      (by simpa [Perm.sumCongr_apply] using congr($h (Sum.inl p)))
  · intro τ hτ; rw [Finset.mem_filter] at hτ
    have hcomm : J * τ = τ * J := by rw [← hτ.2, ← pow_succ, ← pow_succ']
    have hinr : ∀ z : Fin (n % 2), τ (Sum.inr z) = Sum.inr z := fun z ↦ by
      have hz : J (τ (Sum.inr z)) = τ (Sum.inr z) := by
        simpa [Perm.mul_apply, J, Perm.sumCongr_apply] using congr($hcomm (Sum.inr z))
      rcases hτz : τ (Sum.inr z) with p | z'
      · exfalso; rw [hτz] at hz; exact pairFlip_ne p (Sum.inl.inj hz)
      · exact congrArg Sum.inr (Fin.ext (by omega))
    have hinl : ∀ p : Fin m × ZMod 2, ∃ p', τ (Sum.inl p) = Sum.inl p' := fun p ↦ by
      rcases hτp : τ (Sum.inl p) with p' | z
      · exact ⟨p', rfl⟩
      · exact absurd (τ.injective (hτp.trans (hinr z).symm)) (by simp)
    have hinl_inv : ∀ p : Fin m × ZMod 2, ∃ p', τ⁻¹ (Sum.inl p) = Sum.inl p' := fun p ↦ by
      rcases hτp : τ⁻¹ (Sum.inl p) with p' | z
      · exact ⟨p', rfl⟩
      · have h2 : τ (Sum.inr z) = Sum.inl p := by simpa using congrArg τ hτp.symm
        rw [hinr z] at h2; exact absurd h2 (by simp)
    let σ : Perm (Fin m × ZMod 2) :=
      { toFun := fun p ↦ (hinl p).choose, invFun := fun p ↦ (hinl_inv p).choose
        left_inv := fun p ↦ Sum.inl.inj (by
          rw [← (hinl_inv (hinl p).choose).choose_spec, ← (hinl p).choose_spec]; simp)
        right_inv := fun p ↦ Sum.inl.inj (by
          rw [← (hinl (hinl_inv p).choose).choose_spec, ← (hinl_inv p).choose_spec]; simp) }
    have hτeq : Perm.sumCongr σ (1 : Perm (Fin (n % 2))) = τ := Perm.ext fun x ↦ by
      rcases x with p | z; exacts [((hinl p).choose_spec).symm, (hinr z).symm]
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hτeq⟩
    have hpow : Perm.sumCongr (σ ^ k) (1 : Perm (Fin (n % 2))) = J := by
      rw [← one_pow k, ← sumCongr_pow, hτeq, hτ.2]
    exact Perm.ext fun p ↦ @Sum.inl.inj _ (Fin (n % 2)) _ _
      (by simpa [J, Perm.sumCongr_apply] using congr($hpow (Sum.inl p)))

/-! ### Quotient permutations, cocycles, and fiber counts -/

private def liftPerm {m : ℕ} (ρ : Perm (Fin m)) (s : Fin m → ZMod 2) :
    Perm (Fin m × ZMod 2) where
  toFun p := (ρ p.1, p.2 + s p.1)
  invFun q := (ρ⁻¹ q.1, q.2 - s (ρ⁻¹ q.1))
  left_inv p := by simp
  right_inv q := by simp

@[simp]
private lemma liftPerm_apply {m : ℕ} (ρ : Perm (Fin m)) (s : Fin m → ZMod 2)
    (i : Fin m) (b : ZMod 2) : liftPerm ρ s (i, b) = (ρ i, b + s i) := rfl

private lemma liftPerm_pow_apply {m : ℕ} (ρ : Perm (Fin m)) (s : Fin m → ZMod 2)
    (t : ℕ) (i : Fin m) (b : ZMod 2) :
    (liftPerm ρ s ^ t) (i, b) = ((ρ ^ t) i, b + ∑ j ∈ Finset.range t, s ((ρ ^ j) i)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Perm.mul_apply, ih, liftPerm_apply, Finset.sum_range_succ, ← add_assoc,
      ← Perm.mul_apply, ← pow_succ']

private lemma liftPerm_injective {m : ℕ} :
    Function.Injective (fun x : Perm (Fin m) × (Fin m → ZMod 2) ↦ liftPerm x.1 x.2) := by
  rintro ⟨ρ₁, s₁⟩ ⟨ρ₂, s₂⟩ h
  refine Prod.ext (Perm.ext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simpa using congrArg Prod.fst (congr($h (i, (0 : ZMod 2))))
  · simpa using congrArg Prod.snd (congr($h (i, (0 : ZMod 2))))

private lemma exists_liftPerm_of_pow_eq_pairFlip {k m : ℕ} (σ : Perm (Fin m × ZMod 2))
    (hσ : σ ^ k = pairFlip m) :
    ∃ (ρ : Perm (Fin m)) (s : Fin m → ZMod 2), σ = liftPerm ρ s := by
  have hcomm : pairFlip m * σ = σ * pairFlip m := by rw [← hσ, ← pow_succ, ← pow_succ']
  have hfst : ∀ i b, (σ (i, b)).1 = (σ (i, 0)).1 := fun i b ↦ by
    rcases zmod2_cases b with rfl | rfl
    · rfl
    · have h := congrArg Prod.fst (congr($hcomm (i, 0)))
      simp only [Perm.mul_apply, pairFlip_apply, zero_add, pairFlip_fst] at h; exact h.symm
  have hfst_inv : ∀ j b, (σ⁻¹ (j, b)).1 = (σ⁻¹ (j, 0)).1 := fun j b ↦ by
    rcases zmod2_cases b with rfl | rfl
    · rfl
    · have hcomm_inv : pairFlip m * σ⁻¹ = σ⁻¹ * pairFlip m := by
        calc pairFlip m * σ⁻¹ = σ⁻¹ * (σ * pairFlip m) * σ⁻¹ := by group
          _ = σ⁻¹ * (pairFlip m * σ) * σ⁻¹ := by rw [← hcomm]
          _ = σ⁻¹ * pairFlip m := by group
      have h := congrArg Prod.fst (congr($hcomm_inv (j, 0)))
      simp only [Perm.mul_apply, pairFlip_apply, zero_add, pairFlip_fst] at h; exact h.symm
  let ρ : Perm (Fin m) :=
    { toFun := fun i ↦ (σ (i, 0)).1, invFun := fun j ↦ (σ⁻¹ (j, 0)).1
      left_inv := fun i ↦ by dsimp only; rw [← hfst_inv _ ((σ (i, 0)).2)]; simp
      right_inv := fun j ↦ by dsimp only; rw [← hfst _ ((σ⁻¹ (j, 0)).2)]; simp }
  refine ⟨ρ, fun i ↦ (σ (i, 0)).2, Perm.ext fun ⟨i, b⟩ ↦ Prod.ext ?_ ?_⟩
  · rcases zmod2_cases b with rfl | rfl <;> simp [ρ, hfst]
  · rcases zmod2_cases b with rfl | rfl
    · simp
    · have h := congrArg Prod.snd (congr($hcomm (i, 0)))
      simp only [Perm.mul_apply, pairFlip_apply, zero_add, pairFlip_snd] at h
      rw [liftPerm_apply]; dsimp only; rw [← h, add_comm]

private lemma mem_parts_partition_iff_exists_minimalPeriod {m d : ℕ} (ρ : Perm (Fin m)) :
    d ∈ ρ.partition.parts ↔ ∃ x : Fin m, Function.minimalPeriod ρ x = d := by
  classical
  let f : Quotient (SameCycle.setoid ρ) → ℕ :=
    Quotient.lift (Function.minimalPeriod ρ) fun _ _ h ↦ h.minimalPeriod_eq
  have hparts : ρ.partition.parts =
      (Finset.univ : Finset (Quotient (SameCycle.setoid ρ))).val.map f := by
    rw [← fullCycleType_def]; exact fullCycleType_eq_map_univ ρ (Equiv.refl _) fun _ ↦ rfl
  rw [hparts]; simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  refine ⟨fun ⟨O, hO⟩ ↦ ⟨O.out, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨Quotient.mk _ x, hx⟩⟩
  change f (Quotient.mk (SameCycle.setoid ρ) O.out) = d; rw [Quotient.out_eq, hO]

private lemma zmod2_nsmul_eq_ite (c : ℕ) (x : ZMod 2) : c • x = if 2 ∣ c then 0 else x := by
  have hc : (c : ZMod 2) = if 2 ∣ c then 0 else 1 := by
    by_cases h : 2 ∣ c
    · simp [(ZMod.natCast_eq_zero_iff c 2).mpr h, h]
    · rcases zmod2_cases (c : ZMod 2) with h0 | h1
      · exact absurd ((ZMod.natCast_eq_zero_iff c 2).mp h0) h
      · simp [h, h1]
  rw [nsmul_eq_mul, hc]; split_ifs <;> simp

private lemma liftPerm_pow_eq_pairFlip_iff {k m : ℕ} (hk : 1 ≤ k) (ρ : Perm (Fin m))
    [DecidableRel ρ.SameCycle] (s : Fin m → ZMod 2) :
    liftPerm ρ s ^ k = pairFlip m ↔
      (∀ d ∈ ρ.partition.parts, d ∈ sameValDivisors k) ∧
        ∀ O : Quotient (SameCycle.setoid ρ),
          ∑ y with Quotient.mk (SameCycle.setoid ρ) y = O, s y = 1 := by
  have hlift : liftPerm ρ s ^ k = pairFlip m ↔
      ρ ^ k = 1 ∧ ∀ i : Fin m, ∑ j ∈ Finset.range k, s ((ρ ^ j) i) = 1 := by
    constructor
    · intro h; refine ⟨Perm.ext fun i ↦ ?_, fun i ↦ ?_⟩
      · simpa [liftPerm_pow_apply] using congrArg Prod.fst (congr($h (i, (0 : ZMod 2))))
      · simpa [liftPerm_pow_apply] using congrArg Prod.snd (congr($h (i, (0 : ZMod 2))))
    · rintro ⟨hρ, hs⟩; refine Perm.ext fun ⟨i, b⟩ ↦ Prod.ext ?_ ?_
      · simp [liftPerm_pow_apply, hρ]
      · simp [liftPerm_pow_apply, hs i]
  rw [hlift]
  constructor
  · rintro ⟨hρ, hs⟩
    have hper : ∀ i : Fin m, Function.IsPeriodicPt ρ k i := fun i ↦ by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, hρ, Perm.one_apply]
    have hcycle : ∀ i : Fin m, Function.minimalPeriod ρ i ∈ sameValDivisors k ∧
        ∑ y with ρ.SameCycle i y, s y = 1 := fun i ↦ by
      have hsum := sum_range_pow_eq_nsmul_sum_cycle ρ s i (hper i)
      rw [hs i, zmod2_nsmul_eq_ite] at hsum
      have hndvd2 : ¬ 2 ∣ k / Function.minimalPeriod ρ i := fun h2 ↦ by
        rw [ite_eq_left h2] at hsum; exact one_ne_zero hsum
      have hd_dvd : Function.minimalPeriod ρ i ∣ k := (hper i).minimalPeriod_dvd
      have hd_pos : 0 < Function.minimalPeriod ρ i :=
        Function.minimalPeriod_pos_of_mem_periodicPts (ρ.injective.mem_periodicPts i)
      have hndvd_mul : ¬ 2 * Function.minimalPeriod ρ i ∣ k := by
        rintro ⟨r, hr⟩; refine hndvd2 ⟨r, Nat.eq_of_mul_eq_mul_left hd_pos ?_⟩
        rw [Nat.mul_div_cancel' hd_dvd, hr, mul_comm 2 (Function.minimalPeriod ρ i), mul_assoc]
      rw [ite_eq_right hndvd2] at hsum
      exact ⟨(mem_sameValDivisors_iff hk).mpr ⟨hd_dvd, hndvd_mul⟩, hsum.symm⟩
    refine ⟨fun d hd ↦ ?_, fun O ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := (mem_parts_partition_iff_exists_minimalPeriod ρ).mp hd; exact (hcycle x).1
    · induction O using Quotient.inductionOn with | _ x =>
      convert (hcycle x).2 using 2; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]; exact sameCycle_comm
  · rintro ⟨hparts, hs⟩
    have hord : orderOf ρ ∣ k := by
      rw [← lcm_parts_partition]
      exact Multiset.lcm_dvd.mpr fun d hd ↦ dvd_of_mem_sameValDivisors (hparts d hd)
    have hρ : ρ ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
    refine ⟨hρ, fun i ↦ ?_⟩
    have hper : Function.IsPeriodicPt ρ k i := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, hρ, Perm.one_apply]
    have hmem : Function.minimalPeriod ρ i ∈ sameValDivisors k :=
      hparts _ ((mem_parts_partition_iff_exists_minimalPeriod ρ).mpr ⟨i, rfl⟩)
    have hndvd2 : ¬ 2 ∣ k / Function.minimalPeriod ρ i := by
      rintro ⟨r, hr⟩; refine ((mem_sameValDivisors_iff hk).mp hmem).2 ⟨r, ?_⟩
      calc k = Function.minimalPeriod ρ i * (k / Function.minimalPeriod ρ i) :=
          (Nat.mul_div_cancel' (hper.minimalPeriod_dvd)).symm
        _ = 2 * Function.minimalPeriod ρ i * r := by rw [hr]; ring
    rw [sum_range_pow_eq_nsmul_sum_cycle ρ s i hper, zmod2_nsmul_eq_ite, ite_eq_right hndvd2]
    convert hs (Quotient.mk _ i) using 2
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
    exact sameCycle_comm

private lemma card_s_eq_prod_parts {m : ℕ} (ρ : Perm (Fin m)) [DecidableRel ρ.SameCycle] :
    Fintype.card {s : Fin m → ZMod 2 // ∀ O : Quotient (SameCycle.setoid ρ),
      ∑ y with Quotient.mk (SameCycle.setoid ρ) y = O, s y = 1} =
      (ρ.partition.parts.map fun d ↦ 2 ^ (d - 1)).prod := by
  classical
  let Ω := Quotient (SameCycle.setoid ρ)
  let q : Fin m → Ω := Quotient.mk (SameCycle.setoid ρ)
  let isOut (y : Fin m) : Prop := (q y).out = y
  have hout_isOut : ∀ O : Ω, isOut O.out := fun O ↦ congrArg Quotient.out (Quotient.out_eq O)
  have hout_unique : ∀ (O : Ω) (y : Fin m), q y = O → (isOut y ↔ y = O.out) :=
    fun O y hy ↦ ⟨fun h ↦ h.symm.trans (congrArg Quotient.out hy),
      fun h ↦ (congrArg Quotient.out hy).trans h.symm⟩
  have hsum_er : ∀ (O : Ω) (f : Fin m → ZMod 2),
      ∑ z : {z : Fin m // ¬ isOut z}, (if q z.1 = O then f z.1 else 0) =
        ∑ z ∈ (Finset.univ.filter fun z : Fin m ↦ q z = O).erase O.out, f z := fun O f ↦ by
    rw [← Finset.sum_filter (p := fun z : {z : Fin m // ¬ isOut z} ↦ q z.1 = O)]
    refine Finset.sum_bij (fun z _ ↦ z.1)
      (fun z hz ↦ Finset.mem_erase.mpr ⟨fun h ↦ z.2 (h ▸ hout_isOut O),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ⟨⟨z, fun h ↦ (Finset.mem_erase.mp hz).1
        ((hout_unique O z (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2).mp h)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2⟩, rfl⟩) (fun _ _ ↦ rfl)
  let e : {s : Fin m → ZMod 2 // ∀ O : Ω, ∑ y with q y = O, s y = 1} ≃
      ({y : Fin m // ¬ isOut y} → ZMod 2) :=
    { toFun := fun s y ↦ s.1 y.1
      invFun := fun g ↦
        ⟨fun y ↦ if hy : isOut y then
            1 - ∑ z : {z : Fin m // ¬ isOut z}, (if q z.1 = q y then g z else 0)
          else g ⟨y, hy⟩,
        fun O ↦ by
          have hmem : O.out ∈ Finset.univ.filter (fun y : Fin m ↦ q y = O) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq O⟩
          have hout_q : q O.out = O := Quotient.out_eq O
          rw [← Finset.add_sum_erase _ _ hmem, dite_eq_left (hout_isOut O)]
          have hrhs : ∑ z : {z : Fin m // ¬ isOut z}, (if q z.1 = O then g z else 0) =
              ∑ z : {z : Fin m // ¬ isOut z},
                (if q z.1 = O then (if hz : isOut z.1 then 0 else g ⟨z.1, hz⟩) else 0) :=
            Finset.sum_congr rfl fun z _ ↦ by
              split_ifs with hq hz
              · exact absurd hz z.2
              · rfl
              · rfl
          have hsub : ∑ y ∈ (Finset.univ.filter fun y : Fin m ↦ q y = O).erase O.out,
              (if hy : isOut y then
                1 - ∑ z : {z : Fin m // ¬ isOut z}, (if q z.1 = q y then g z else 0)
              else g ⟨y, hy⟩) =
              ∑ z : {z : Fin m // ¬ isOut z}, (if q z.1 = O then g z else 0) := by
            rw [hrhs, hsum_er O (fun z ↦ if hz : isOut z then 0 else g ⟨z, hz⟩)]
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hny : ¬ isOut y := fun h ↦ (Finset.mem_erase.mp hy).1
              ((hout_unique O y (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2).mp h)
            rw [dite_eq_right hny, dite_eq_right hny]
          rw [hsub, hout_q]; ring⟩
      left_inv := fun s ↦ by
        ext y; dsimp only
        by_cases hy : isOut y
        · rw [dite_eq_left hy, hsum_er (q y) s.1]
          have hs := s.2 (q y)
          have hmem : y ∈ Finset.univ.filter (fun z : Fin m ↦ q z = q y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          rw [← Finset.add_sum_erase _ _ hmem] at hs
          rw [hy]
          exact sub_eq_iff_eq_add.mpr hs.symm
        · rw [dite_eq_right hy]
      right_inv := fun g ↦ by ext ⟨y, hy⟩; dsimp only; rw [dite_eq_right hy] }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card 2]
  have hout_card : Fintype.card {y : Fin m // isOut y} = Fintype.card Ω :=
    Fintype.card_congr ⟨fun y ↦ q y.1, fun O ↦ ⟨O.out, hout_isOut O⟩,
      fun y ↦ Subtype.ext y.2, fun O ↦ Quotient.out_eq O⟩
  have hnot_card : Fintype.card {y : Fin m // ¬ isOut y} = m - Fintype.card Ω := by
    have hadd := Fintype.card_subtype_compl isOut
    rw [Fintype.card_fin, hout_card] at hadd; exact hadd
  have hparts_card : ρ.partition.parts.card = Fintype.card Ω := by
    let f : Ω → ℕ := Quotient.lift (Function.minimalPeriod ρ) fun _ _ h ↦ h.minimalPeriod_eq
    have hparts : ρ.partition.parts = (Finset.univ : Finset Ω).val.map f := by
      rw [← fullCycleType_def]; exact fullCycleType_eq_map_univ ρ (Equiv.refl _) fun _ ↦ rfl
    rw [hparts, Multiset.card_map, Finset.card_val, Finset.card_univ]
  have hpow_parts : ∀ p : Multiset ℕ, (∀ d ∈ p, 1 ≤ d) →
      (p.map fun d ↦ 2 ^ (d - 1)).prod = 2 ^ (p.sum - p.card) ∧ p.card ≤ p.sum := by
    intro p hp; induction p using Multiset.induction_on with
    | empty => simp
    | @cons d p ih =>
      have hd1 := hp d (Multiset.mem_cons_self _ _)
      obtain ⟨h1, h2⟩ := ih fun x hx ↦ hp x (Multiset.mem_cons_of_mem hx)
      refine ⟨?_, by rw [Multiset.card_cons, Multiset.sum_cons]; omega⟩
      rw [Multiset.map_cons, Multiset.prod_cons, h1, ← pow_add, Multiset.sum_cons,
        Multiset.card_cons]; congr 1; omega
  have hsum_parts : ρ.partition.parts.sum = m := by rw [ρ.partition.parts_sum, Fintype.card_fin]
  rw [hnot_card, (hpow_parts _ fun d hd ↦ ρ.partition.parts_pos hd).1, hsum_parts, hparts_card]

/-! ### Cycle-type multiplicities and centralizer denominator -/

private def targetParts {k : ℕ} (a : sameValDivisors k → ℕ) : Multiset ℕ :=
  ∑ d : sameValDivisors k, Multiset.replicate (a d) d.1

private lemma targetParts_sum {k n : ℕ} {a : sameValDivisors k → ℕ}
    (ha : a ∈ revPowerConfigs k n) : (targetParts a).sum = n / 2 := by
  rw [mem_revPowerConfigs_iff] at ha
  rw [targetParts, ← Multiset.coe_sumAddMonoidHom, map_sum]; simpa using ha

private lemma targetParts_mem {k : ℕ} (a : sameValDivisors k → ℕ) {x : ℕ}
    (hx : x ∈ targetParts a) : x ∈ sameValDivisors k := by
  change x ∈ ∑ d ∈ (Finset.univ : Finset (sameValDivisors k)), Multiset.replicate (a d) d.1 at hx
  generalize (Finset.univ : Finset (sameValDivisors k)) = s at hx
  induction s using Finset.induction with
  | empty => simp at hx
  | insert d s hds ih =>
    rw [Finset.sum_insert hds, Multiset.mem_add] at hx
    rcases hx with h | h
    · rw [Multiset.eq_of_mem_replicate h]; exact d.2
    · exact ih h

private lemma targetParts_count {k : ℕ} (a : sameValDivisors k → ℕ) (x : ℕ) :
    (targetParts a).count x = if hx : x ∈ sameValDivisors k then a ⟨x, hx⟩ else 0 := by
  classical
  rw [targetParts, ← Multiset.coe_countAddMonoidHom, map_sum]
  simp only [Multiset.coe_countAddMonoidHom, Multiset.count_replicate]
  split_ifs with hx
  · rw [Finset.sum_eq_single ⟨x, hx⟩]
    · simp
    · intro d _ hd; exact ite_eq_right fun h ↦ hd (Subtype.ext h)
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · exact Finset.sum_eq_zero fun d _ ↦ by
      split_ifs with h
      · exact absurd (h ▸ d.2) hx
      · rfl

private lemma prod_targetParts_map {k : ℕ} (a : sameValDivisors k → ℕ) (f : ℕ → ℕ) :
    ((targetParts a).map f).prod = ∏ d : sameValDivisors k, (f d.1) ^ (a d) := by
  change ((∑ d ∈ (Finset.univ : Finset (sameValDivisors k)),
    Multiset.replicate (a d) d.1).map f).prod = _
  generalize (Finset.univ : Finset (sameValDivisors k)) = s
  induction s using Finset.induction with
  | empty => simp
  | insert d s hds ih =>
    rw [Finset.sum_insert hds, Multiset.map_add, Multiset.prod_add, ih, Finset.prod_insert hds,
      Multiset.map_replicate, Multiset.prod_replicate]

private lemma targetParts_split {k : ℕ} (a : sameValDivisors k → ℕ) :
    (targetParts a).filter (2 ≤ ·) + Multiset.replicate ((targetParts a).count 1) 1 =
      targetParts a := by
  have h1_le : ∀ x ∈ targetParts a, 1 ≤ x :=
    fun x hx ↦ one_le_of_mem_sameValDivisors (targetParts_mem a hx)
  have hfilt : (targetParts a).filter (fun x : ℕ ↦ ¬ 2 ≤ x) =
      (targetParts a).filter (1 = ·) :=
    Multiset.filter_congr fun x hx ↦ by have hx1 := h1_le x hx; omega
  have hnot : (targetParts a).filter (fun x : ℕ ↦ ¬ 2 ≤ x) =
      Multiset.replicate ((targetParts a).count 1) 1 := by
    rw [hfilt, Multiset.eq_replicate]
    exact ⟨(Multiset.count_eq_card_filter_eq _ 1).symm,
      fun x hx ↦ (Multiset.mem_filter.mp hx).2.symm⟩
  rw [← hnot, Multiset.filter_add_not]

private lemma denom_eq_centralizer_term {k n : ℕ} {a : sameValDivisors k → ℕ}
    (ha : a ∈ revPowerConfigs k n) :
    (n / 2 - ((targetParts a).filter (2 ≤ ·)).sum).factorial *
        ((targetParts a).filter (2 ≤ ·)).prod *
        (∏ x ∈ ((targetParts a).filter (2 ≤ ·)).toFinset,
          (((targetParts a).filter (2 ≤ ·)).count x).factorial) =
      ∏ d : sameValDivisors k, (a d).factorial * d.1 ^ (a d) := by
  classical
  set c := (targetParts a).filter (2 ≤ ·)
  have hsplit := targetParts_split a
  have hsum : n / 2 - c.sum = (targetParts a).count 1 := by
    have hts := targetParts_sum ha
    rw [← hsplit, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hts
    change c.sum + (targetParts a).count 1 = n / 2 at hts
    exact Nat.sub_eq_of_eq_add (by linarith)
  have hprod_c : c.prod = ∏ d : sameValDivisors k, d.1 ^ (a d) := by
    have hp := prod_targetParts_map a id; rw [Multiset.map_id] at hp; dsimp only [id] at hp
    rw [← hp, ← hsplit, Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one]
  have hcount_fact : ((targetParts a).count 1).factorial *
      ∏ x ∈ c.toFinset, (c.count x).factorial = ∏ d : sameValDivisors k, (a d).factorial := by
    have hsub : c.toFinset ⊆ (sameValDivisors k).filter (2 ≤ ·) := fun x hx ↦ by
      rw [Multiset.mem_toFinset, Multiset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨targetParts_mem a hx.1, hx.2⟩
    have hprod_ge2 : ∏ x ∈ c.toFinset, (c.count x).factorial =
        ∏ x ∈ (sameValDivisors k).filter (2 ≤ ·), ((targetParts a).count x).factorial := by
      rw [← Finset.prod_subset hsub]
      · exact Finset.prod_congr rfl fun x hx ↦ by
          rw [Multiset.mem_toFinset, Multiset.mem_filter] at hx
          rw [Multiset.count_filter_of_pos hx.2]
      · intro x hx hnx; rw [Multiset.mem_toFinset] at hnx
        rw [Multiset.count_eq_zero_of_notMem fun h ↦
          hnx (Multiset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hx).2⟩), Nat.factorial_zero]
    rw [hprod_ge2]
    have hprod_s : ∏ x ∈ sameValDivisors k, ((targetParts a).count x).factorial =
        ((targetParts a).count 1).factorial *
          ∏ x ∈ (sameValDivisors k).filter (2 ≤ ·), ((targetParts a).count x).factorial := by
      rw [← Finset.prod_filter_mul_prod_filter_not (sameValDivisors k) (· = 1)]
      congr 1
      · by_cases h1 : (1 : ℕ) ∈ sameValDivisors k
        · rw [Finset.filter_eq' (sameValDivisors k) 1, ite_eq_left h1, Finset.prod_singleton]
        · rw [Finset.filter_eq' (sameValDivisors k) 1, ite_eq_right h1, Finset.prod_empty,
            Multiset.count_eq_zero_of_notMem fun h ↦ h1 (targetParts_mem a h), Nat.factorial_zero]
      · refine Finset.prod_congr (by
          ext x; simp only [Finset.mem_filter, and_congr_right_iff]
          intro hx; have hx1 := one_le_of_mem_sameValDivisors hx; omega) fun _ _ ↦ rfl
    rw [← hprod_s, ← Finset.prod_coe_sort (sameValDivisors k)]
    exact Finset.prod_congr rfl fun d _ ↦ by rw [targetParts_count a d.1, dite_eq_left d.2]
  rw [hsum, hprod_c, Finset.prod_mul_distrib]
  calc ((targetParts a).count 1).factorial * (∏ d : sameValDivisors k, d.1 ^ a d) *
        ∏ x ∈ c.toFinset, (c.count x).factorial =
      (((targetParts a).count 1).factorial * ∏ x ∈ c.toFinset, (c.count x).factorial) *
        ∏ d : sameValDivisors k, d.1 ^ a d := by ring
    _ = _ := by rw [hcount_fact]

private lemma partition_parts_eq_targetParts_iff {k n : ℕ}
    {a : sameValDivisors k → ℕ} (ρ : Perm (Fin (n / 2))) :
    ρ.partition.parts = targetParts a ↔
      (∀ d ∈ ρ.partition.parts, d ∈ sameValDivisors k) ∧
        (fun d : sameValDivisors k ↦ ρ.partition.parts.count d.1) = a := by
  constructor
  · intro h; rw [h]
    exact ⟨fun d hd ↦ targetParts_mem a hd, funext fun d ↦ by
      rw [targetParts_count a d.1, dite_eq_left d.2]⟩
  · rintro ⟨hmem, hcnt⟩; ext x; rw [targetParts_count a x]
    split_ifs with hx
    · exact congrFun hcnt ⟨x, hx⟩
    · exact Multiset.count_eq_zero_of_notMem fun h ↦ hx (hmem x h)

private lemma partition_parts_eq_targetParts_iff_cycleType {k n : ℕ}
    {a : sameValDivisors k → ℕ} (ha : a ∈ revPowerConfigs k n) (ρ : Perm (Fin (n / 2))) :
    ρ.partition.parts = targetParts a ↔ ρ.cycleType = (targetParts a).filter (2 ≤ ·) := by
  refine ⟨fun h ↦ by rw [← filter_parts_partition_eq_cycleType, h], fun h ↦ ?_⟩
  have hsplit := targetParts_split a
  have hsum : n / 2 - ((targetParts a).filter (2 ≤ ·)).sum = (targetParts a).count 1 := by
    have hts := targetParts_sum ha
    rw [← hsplit, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hts
    exact Nat.sub_eq_of_eq_add (by linarith)
  rw [parts_partition, Fintype.card_fin, ← sum_cycleType, h, hsum, hsplit]

/-! ### Theorem 1.5: counting `π` with `π ^ k = Fin.revPerm` -/

/-- Exact divisibility of the centralizer factor for each configuration in `revPowerConfigs k n`. -/
theorem dvd_factorial_of_mem_revPowerConfigs {k n : ℕ}
    {a : sameValDivisors k → ℕ} (ha : a ∈ revPowerConfigs k n) :
    (∏ d : sameValDivisors k, (a d).factorial * d.1 ^ (a d)) ∣ (n / 2).factorial := by
  classical
  let c := (targetParts a).filter (2 ≤ ·)
  have hc_sum : c.sum ≤ n / 2 := Nat.le_add_right c.sum _ |>.trans_eq
    (by rw [← Multiset.sum_add, Multiset.filter_add_not]; exact targetParts_sum ha)
  have hmul := card_of_cycleType_mul_eq (Fin (n / 2)) c
  rw [Fintype.card_fin, ite_eq_left ⟨hc_sum, fun x hx ↦ (Multiset.mem_filter.mp hx).2⟩,
    denom_eq_centralizer_term ha] at hmul
  exact ⟨(Finset.univ.filter fun g : Perm (Fin (n / 2)) ↦ g.cycleType = c).card, by linarith⟩

private lemma sum_count_mul_eq_sum {s : Finset ℕ} {P : Multiset ℕ} (hP : ∀ x ∈ P, x ∈ s) :
    ∑ d : s, P.count d.1 * d.1 = P.sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | @cons x t ih =>
    have hx : x ∈ s := hP x (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons, ← ih fun y hy ↦ hP y (Multiset.mem_cons_of_mem hy), add_comm x]
    simp_rw [Multiset.count_cons, add_mul, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_eq_single ⟨x, hx⟩]
    · simp
    · intro d _ hd
      split_ifs with h
      · exact absurd (Subtype.ext h) hd
      · simp
    · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma card_s_fiber {k m : ℕ} (hk : 1 ≤ k) (ρ : Perm (Fin m)) :
    (Finset.univ.filter fun s : Fin m → ZMod 2 ↦ liftPerm ρ s ^ k = pairFlip m).card =
      if ∀ d ∈ ρ.partition.parts, d ∈ sameValDivisors k then
        (ρ.partition.parts.map fun d ↦ 2 ^ (d - 1)).prod
      else 0 := by
  classical
  by_cases hmem : ∀ d ∈ ρ.partition.parts, d ∈ sameValDivisors k
  · rw [ite_eq_left hmem, ← Fintype.card_subtype]
    let P (s : Fin m → ZMod 2) : Prop := ∀ O : Quotient (SameCycle.setoid ρ),
      ∑ y with Quotient.mk (SameCycle.setoid ρ) y = O, s y = 1
    have hcard : Fintype.card {s : Fin m → ZMod 2 // liftPerm ρ s ^ k = pairFlip m} =
        Fintype.card {s : Fin m → ZMod 2 // P s} :=
      Fintype.card_congr
        ⟨fun s ↦ ⟨s.1, fun O ↦ by convert ((liftPerm_pow_eq_pairFlip_iff hk ρ s.1).mp s.2).2 O⟩,
         fun s ↦ ⟨s.1, (liftPerm_pow_eq_pairFlip_iff hk ρ s.1).mpr
           ⟨hmem, fun O ↦ by convert s.2 O⟩⟩,
         fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    rw [hcard]
    convert card_s_eq_prod_parts ρ
  · rw [ite_eq_right hmem, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    exact hmem ((liftPerm_pow_eq_pairFlip_iff hk ρ s).mp hs).1

private lemma card_pow_eq_revPerm_fiber_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦ π ^ k = Fin.revPerm).card =
      ∑ a ∈ revPowerConfigs k n,
        (Finset.univ.filter fun ρ : Perm (Fin (n / 2)) ↦
            ρ.cycleType = (targetParts a).filter (2 ≤ ·)).card *
          ∏ d : sameValDivisors k, 2 ^ (a d * (d.1 - 1)) := by
  classical
  rw [card_pow_eq_revPerm_eq_card_lifted]
  set m := n / 2
  set GoodRho := Finset.univ.filter
    fun ρ : Perm (Fin m) ↦ ∀ d ∈ ρ.partition.parts, d ∈ sameValDivisors k
  have h1 : (Finset.univ.filter fun σ : Perm (Fin m × ZMod 2) ↦ σ ^ k = pairFlip m).card =
      (Finset.univ.filter fun p : Perm (Fin m) × (Fin m → ZMod 2) ↦
        liftPerm p.1 p.2 ^ k = pairFlip m).card := by
    refine (Finset.card_bij (fun p _ ↦ liftPerm p.1 p.2)
      (fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ liftPerm_injective h) ?_).symm
    intro σ hσ
    obtain ⟨ρ, s, rfl⟩ := exists_liftPerm_of_pow_eq_pairFlip σ (Finset.mem_filter.mp hσ).2
    exact ⟨(ρ, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩, rfl⟩
  have h2 : (Finset.univ.filter fun p : Perm (Fin m) × (Fin m → ZMod 2) ↦
        liftPerm p.1 p.2 ^ k = pairFlip m).card =
      ∑ ρ ∈ GoodRho, (ρ.partition.parts.map fun d ↦ 2 ^ (d - 1)).prod := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hterm : ∀ ρ : Perm (Fin m),
        (∑ s : Fin m → ZMod 2, if liftPerm ρ s ^ k = pairFlip m then 1 else 0) =
          if ρ ∈ GoodRho then (ρ.partition.parts.map fun d ↦ 2 ^ (d - 1)).prod else 0 := by
      intro ρ
      rw [← Finset.card_filter, card_s_fiber hk ρ]
      simp [GoodRho]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, h2]
  let cfg (ρ : Perm (Fin m)) : sameValDivisors k → ℕ := fun d ↦ ρ.partition.parts.count d.1
  have hmaps : ∀ ρ ∈ GoodRho, cfg ρ ∈ revPowerConfigs k n := fun ρ hρ ↦ by
    rw [mem_revPowerConfigs_iff, show ∑ d : sameValDivisors k, cfg ρ d * d.1 =
      ρ.partition.parts.sum from sum_count_mul_eq_sum (Finset.mem_filter.mp hρ).2,
      ρ.partition.parts_sum, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hfilt : GoodRho.filter (fun ρ ↦ cfg ρ = a) =
      Finset.univ.filter fun ρ : Perm (Fin m) ↦ ρ.cycleType = (targetParts a).filter (2 ≤ ·) := by
    ext ρ; simp only [GoodRho, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← partition_parts_eq_targetParts_iff_cycleType ha ρ, partition_parts_eq_targetParts_iff ρ]
  rw [hfilt]
  have hconst : ∀ ρ ∈ Finset.univ.filter (fun ρ : Perm (Fin m) ↦
      ρ.cycleType = (targetParts a).filter (2 ≤ ·)),
      (ρ.partition.parts.map fun d ↦ 2 ^ (d - 1)).prod =
        ∏ d : sameValDivisors k, 2 ^ (a d * (d.1 - 1)) := by
    intro ρ hρ; rw [Finset.mem_filter] at hρ
    rw [← partition_parts_eq_targetParts_iff_cycleType ha ρ] at hρ
    rw [hρ.2, prod_targetParts_map]
    exact Finset.prod_congr rfl fun d _ ↦ by rw [← pow_mul, mul_comm (a d)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

/-- Natural-number enumeration for **Theorem 1.5**: for `1 ≤ k`, the number of permutations
$\pi \in \mathfrak{S}_n$ with $\pi^k = \mathrm{rev}$ equals the sum over `revPowerConfigs k n` of
exact integer quotients
$\frac{\lfloor n / 2 \rfloor ! \cdot \prod_d 2^{a_d (d - 1)}}{\prod_d a_d! d^{a_d}}$. -/
theorem card_pow_eq_revPerm_nat {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦ π ^ k = Fin.revPerm).card =
      ∑ a ∈ revPowerConfigs k n,
        ((n / 2).factorial * ∏ d : sameValDivisors k, 2 ^ (a d * (d.1 - 1))) /
          ∏ d : sameValDivisors k, (a d).factorial * d.1 ^ (a d) := by
  classical
  rw [card_pow_eq_revPerm_fiber_sum hk n]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  let c := (targetParts a).filter (2 ≤ ·)
  have hc_sum : c.sum ≤ n / 2 := Nat.le_add_right c.sum _ |>.trans_eq
    (by rw [← Multiset.sum_add, Multiset.filter_add_not]; exact targetParts_sum ha)
  have hmul := card_of_cycleType_mul_eq (Fin (n / 2)) c
  rw [Fintype.card_fin, ite_eq_left ⟨hc_sum, fun x hx ↦ (Multiset.mem_filter.mp hx).2⟩,
    denom_eq_centralizer_term ha] at hmul
  have hden_pos : 0 < ∏ d : sameValDivisors k, (a d).factorial * d.1 ^ (a d) :=
    Finset.prod_pos fun d _ ↦ mul_pos (Nat.factorial_pos _)
      (pow_pos (one_le_of_mem_sameValDivisors d.2) _)
  rw [Nat.eq_div_of_mul_eq_left hden_pos.ne' hmul,
    Nat.div_mul_right_comm (dvd_factorial_of_mem_revPowerConfigs ha)]

/-- **Theorem 1.5** (`arXiv:2408.01211`, lines 112–116): for every positive integer $k \ge 1$ and
every $n \in \mathbb{N}$, the number of permutations $\pi \in \mathfrak{S}_n$ such that $\pi^k$
equals the decreasing permutation `Fin.revPerm` is
$$\sum_{a \in S_k(n)} \frac{\lfloor n/2 \rfloor! \cdot \prod_d 2^{a_d (d - 1)}}
{\prod_d a_d! d^{a_d}}.$$ -/
theorem card_pow_eq_revPerm {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ((Finset.univ.filter fun π : Perm (Fin n) ↦ π ^ k = Fin.revPerm).card : ℚ) =
      ∑ a ∈ revPowerConfigs k n,
        ((n / 2).factorial : ℚ) * (∏ d : sameValDivisors k, (2 : ℚ) ^ (a d * (d.1 - 1))) /
          ∏ d : sameValDivisors k, ((a d).factorial : ℚ) * (d.1 : ℚ) ^ (a d) := by
  rw [card_pow_eq_revPerm_nat hk n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hdvd := dvd_mul_of_dvd_left (dvd_factorial_of_mem_revPowerConfigs ha)
    (∏ d : sameValDivisors k, 2 ^ (a d * (d.1 - 1)))
  rw [Rat.natCast_div _ _ hdvd]; push_cast; rfl

/-- Natural-number enumeration of permutations $\pi \in \mathfrak{S}_n$ whose $k$-th power has
maximum descent count $n - 1$. -/
theorem card_pow_descentCount_eq_pred_nat {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k).descentCount = n - 1).card =
      ∑ a ∈ revPowerConfigs k n,
        ((n / 2).factorial * ∏ d : sameValDivisors k, 2 ^ (a d * (d.1 - 1))) /
          ∏ d : sameValDivisors k, (a d).factorial * d.1 ^ (a d) := by
  simp_rw [descentCount_eq_pred_iff_eq_revPerm]; exact card_pow_eq_revPerm_nat hk n

/-- Equivalent maximum-descent formulation of **Theorem 1.5**: for every positive integer
$k \ge 1$ and $n \in \mathbb{N}$, the number of permutations $\pi \in \mathfrak{S}_n$ with
$\mathrm{des}(\pi^k) = n - 1$ equals the sum over `revPowerConfigs k n`. -/
theorem card_pow_descentCount_eq_pred {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ((Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k).descentCount = n - 1).card : ℚ) =
      ∑ a ∈ revPowerConfigs k n,
        ((n / 2).factorial : ℚ) * (∏ d : sameValDivisors k, (2 : ℚ) ^ (a d * (d.1 - 1))) /
          ∏ d : sameValDivisors k, ((a d).factorial : ℚ) * (d.1 : ℚ) ^ (a d) := by
  simp_rw [descentCount_eq_pred_iff_eq_revPerm]; exact card_pow_eq_revPerm hk n

/-! ### Vanishing criterion and small-$n$ checks -/

/-- Equivalence between $2^{\nu_2(k)} \nmid \lfloor n / 2 \rfloor$ and
$n \not\equiv 0, 1 \pmod{2^{\nu_2(k) + 1}}$. -/
theorem not_pow_padicValNat_dvd_half_iff (k n : ℕ) :
    ¬ 2 ^ padicValNat 2 k ∣ n / 2 ↔
      n % 2 ^ (padicValNat 2 k + 1) ≠ 0 ∧ n % 2 ^ (padicValNat 2 k + 1) ≠ 1 := by
  set P := 2 ^ padicValNat 2 k
  have hP : 0 < P := pow_pos (by omega) _
  rw [show 2 ^ (padicValNat 2 k + 1) = 2 * P by rw [pow_succ']]
  have hmod : n % (2 * P) = 2 * ((n / 2) % P) + n % 2 := by
    have hq : n = (2 * P) * (n / 2 / P) + (2 * ((n / 2) % P) + n % 2) := by
      have h1 := Nat.div_add_mod n 2; have h2 := Nat.div_add_mod (n / 2) P
      have hmul : (2 * P) * (n / 2 / P) = 2 * (P * (n / 2 / P)) := by ring
      omega
    have hlt : 2 * ((n / 2) % P) + n % 2 < 2 * P := by
      have hr := Nat.mod_lt (n / 2) hP; have hm : n % 2 < 2 := Nat.mod_lt _ (by omega); omega
    conv_lhs => rw [hq]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmod, Nat.dvd_iff_mod_eq_zero]
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h0 <;> rw [h0] <;> omega

/-- If $2^{\nu_2(k)} \nmid \lfloor n / 2 \rfloor$, then `revPowerConfigs k n` is empty. -/
theorem revPowerConfigs_eq_empty_of_not_dvd {k n : ℕ}
    (hndvd : ¬ 2 ^ padicValNat 2 k ∣ n / 2) : revPowerConfigs k n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha; rw [mem_revPowerConfigs_iff] at ha; apply hndvd; rw [← ha]
  exact Finset.dvd_sum fun d _ ↦
    dvd_mul_of_dvd_right (pow_padicValNat_dvd_of_mem_sameValDivisors d.2) _

/-- If $n \not\equiv 0, 1 \pmod{2^{\nu_2(k) + 1}}$, then `revPowerConfigs k n` is empty. -/
theorem revPowerConfigs_eq_empty_of_not_mod {k n : ℕ}
    (hmod0 : n % 2 ^ (padicValNat 2 k + 1) ≠ 0)
    (hmod1 : n % 2 ^ (padicValNat 2 k + 1) ≠ 1) :
    revPowerConfigs k n = ∅ :=
  revPowerConfigs_eq_empty_of_not_dvd ((not_pow_padicValNat_dvd_half_iff k n).mpr ⟨hmod0, hmod1⟩)

/-- **Vanishing remark** (`arXiv:2408.01211`, line 125): if `1 ≤ k` and
$n \not\equiv 0, 1 \pmod{2^{\nu_2(k) + 1}}$, then no permutation $\pi \in \mathfrak{S}_n$
satisfies $\pi^k = \mathrm{rev}$. -/
theorem card_pow_eq_revPerm_eq_zero_of_not_mod {k n : ℕ} (hk : 1 ≤ k)
    (hmod0 : n % 2 ^ (padicValNat 2 k + 1) ≠ 0)
    (hmod1 : n % 2 ^ (padicValNat 2 k + 1) ≠ 1) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦ π ^ k = Fin.revPerm).card = 0 := by
  rw [card_pow_eq_revPerm_nat hk n, revPowerConfigs_eq_empty_of_not_mod hmod0 hmod1,
    Finset.sum_empty]

/-- Equivalent maximum-descent form of the vanishing remark: if `1 ≤ k` and
$n \not\equiv 0, 1 \pmod{2^{\nu_2(k) + 1}}$, then no permutation $\pi \in \mathfrak{S}_n$ has
$\mathrm{des}(\pi^k) = n - 1$. -/
theorem card_pow_descentCount_eq_pred_eq_zero_of_not_mod {k n : ℕ} (hk : 1 ≤ k)
    (hmod0 : n % 2 ^ (padicValNat 2 k + 1) ≠ 0)
    (hmod1 : n % 2 ^ (padicValNat 2 k + 1) ≠ 1) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k).descentCount = n - 1).card = 0 := by
  simp_rw [descentCount_eq_pred_iff_eq_revPerm]
  exact card_pow_eq_revPerm_eq_zero_of_not_mod hk hmod0 hmod1

private lemma sameValDivisors_two : sameValDivisors 2 = {2} := by
  ext d; rw [mem_sameValDivisors_iff (by omega), Finset.mem_singleton]
  refine ⟨fun ⟨hdvd, hndvd⟩ ↦ ?_, by rintro rfl; exact ⟨dvd_rfl, by omega⟩⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  have hpos : 1 ≤ d := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdvd
  rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
  · exact absurd (by norm_num : 2 * 1 ∣ 2) hndvd
  · rfl

/-- Sanity check at `(k, n) = (2, 4)`: two permutations in $\mathfrak{S}_4$ satisfy
$\pi^2 = \mathrm{rev}$. -/
theorem card_pow_two_four_eq_two :
    (Finset.univ.filter fun π : Perm (Fin 4) ↦ π ^ 2 = Fin.revPerm).card = 2 := by
  rw [card_pow_eq_revPerm_nat (by omega) 4]
  have h2 : 2 ∈ sameValDivisors 2 := by rw [sameValDivisors_two]; simp
  have hu : ∀ d : sameValDivisors 2, d = ⟨2, h2⟩ := fun ⟨d, hd⟩ ↦ by
    rw [sameValDivisors_two, Finset.mem_singleton] at hd; exact Subtype.ext hd
  have hval2 : (⟨2, h2⟩ : sameValDivisors 2).1 = 2 := rfl
  have huniq : revPowerConfigs 2 4 = {fun _ ↦ 1} := by
    ext a
    rw [mem_revPowerConfigs_iff, Finset.mem_singleton,
      Finset.sum_eq_single ⟨2, h2⟩ (fun d _ hd ↦ absurd (hu d) hd) (by simp), hval2]
    exact ⟨fun ha ↦ funext fun d ↦ by rw [hu d]; omega, by rintro rfl; norm_num⟩
  rw [huniq, Finset.sum_singleton,
    Finset.prod_eq_single ⟨2, h2⟩ (fun d _ hd ↦ absurd (hu d) hd) (by simp),
    Finset.prod_eq_single ⟨2, h2⟩ (fun d _ hd ↦ absurd (hu d) hd) (by simp)]
  norm_num

/-- Sanity check at `(k, n) = (2, 6)`: no permutation in $\mathfrak{S}_6$ satisfies
$\pi^2 = \mathrm{rev}$. -/
theorem card_pow_two_six_eq_zero :
    (Finset.univ.filter fun π : Perm (Fin 6) ↦ π ^ 2 = Fin.revPerm).card = 0 := by
  have hval : padicValNat 2 2 = 1 := by
    rw [Nat.padicValNat_def]; exact Nat.multiplicity_self (by omega)
  refine card_pow_eq_revPerm_eq_zero_of_not_mod (by omega) ?_ ?_ <;> rw [hval] <;> decide

end Papers.arxiv_2408_01211
