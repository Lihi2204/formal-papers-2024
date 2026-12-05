module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Hridesh Kumar, "Local
   permutation polynomials and their companions", arXiv:2408.03382,
   https://arxiv.org/abs/2408.03382, DOI: https://doi.org/10.1016/j.ffa.2025.102717. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03382.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin

/-!
# Cycle Cardinality Lemma (Lemma 4.7) and Two-Cycle Group Infrastructure

This module proves:
1. Lemma 4.7 of Hasan–Kumar (`arXiv:2408.03382`): for an even integer `t ≥ 2`
   and a `t`-cycle `C = (v_0, …, v_{t-1})`, the set `A` always has cardinality `t`
   (`card_cycleSetA`), while the set `B` has cardinality `t` if and only if `¬ (3 ∣ t)`
   (`card_cycleSetB_iff`).
2. `cycleSetB_counterexample_six`: a concrete counterexample over the finite field `ZMod 7`
   with `t = 6` (`2 ≤ 6 ≤ 7`, even) where `|A| = 6` but `|B| = 2 ≠ 6`, documenting the
   erratum in Lemma 4.7 (`README.md#formalization-notes`). Downstream Theorems 4.8–4.10 use powers
   of `2` for `t`,
   so `¬ (3 ∣ t)` holds in every application.
3. Shared two-cycle permutation group infrastructure (`twoCyclePerm`, `twoCycleSubgroup_spec`,
   `twoCyclePerm_eq_formPerm_mul`, `intersectsSimply_of_piecewise_twoCycle`) used by Families 1–3.
-/

namespace Papers.arxiv_2408_03382

public section

section Lemma45

/-- The exponent sequence for set `A` in Lemma 4.7:
`t - 2 - 2s` for `0 ≤ s < t/2` and `t - 2 - 2(s - t/2)` for `t/2 ≤ s < t`. -/
def cycleExpA (t s : ℕ) : ℕ :=
  if s < t / 2 then t - 2 - 2 * s else t - 2 - 2 * (s - t / 2)

/-- The exponent sequence for set `B` in Lemma 4.7:
`2s` for `0 ≤ s < t/2` and `2(s - t/2)` for `t/2 ≤ s < t`. -/
def cycleExpB (t s : ℕ) : ℕ :=
  if s < t / 2 then 2 * s else 2 * (s - t / 2)

/-- Set `A` in Lemma 4.7:
`{C^{t-2}(v_0), C^{t-4}(v_1), …, C^0(v_{(t-2)/2}), C^{t-2}(v_{t/2}), …, C^0(v_{t-1})}`. -/
def cycleSetA {α : Type*} [DecidableEq α] (t : ℕ) (C : Equiv.Perm α) (v : Fin t → α) :
    Finset α :=
  Finset.univ.image fun s : Fin t ↦ (C ^ cycleExpA t s.val) (v s)

/-- Set `B` in Lemma 4.7:
`{C^0(v_0), C^2(v_1), …, C^{t-2}(v_{(t-2)/2}), C^0(v_{t/2}), …, C^{t-2}(v_{t-1})}`. -/
def cycleSetB {α : Type*} [DecidableEq α] (t : ℕ) (C : Equiv.Perm α) (v : Fin t → α) :
    Finset α :=
  Finset.univ.image fun s : Fin t ↦ (C ^ cycleExpB t s.val) (v s)

/-- Action of powers of a `t`-cycle `C` on its cycle elements `v_0, …, v_{t-1}`. -/
lemma cycle_pow_apply {α : Type*} {t : ℕ} (ht : 0 < t) {C : Equiv.Perm α} {v : Fin t → α}
    (hC : ∀ s : Fin t, C (v s) = v ⟨(s.val + 1) % t, Nat.mod_lt _ ht⟩) :
    ∀ (k : ℕ) (s : Fin t), (C ^ k) (v s) = v ⟨(s.val + k) % t, Nat.mod_lt _ ht⟩ := by
  intro k
  induction k with
  | zero =>
    intro s
    simp [Nat.mod_eq_of_lt s.isLt]
  | succ k ih =>
    intro s
    rw [pow_succ', Equiv.Perm.mul_apply, ih s, hC]
    congr 1
    ext
    simp only [Nat.mod_add_mod, Nat.add_assoc]

/-- Action of `List.formPerm` on a nodup `List.ofFn v` rotates indices by `+1 mod t`. -/
lemma formPerm_ofFn_apply {α : Type*} [DecidableEq α] {t : ℕ} (ht : 0 < t)
    {v : Fin t → α} (hv : Function.Injective v) (s : Fin t) :
    (List.ofFn v).formPerm (v s) = v ⟨(s.val + 1) % t, Nat.mod_lt _ ht⟩ := by
  have hnd : (List.ofFn v).Nodup := List.nodup_ofFn.mpr hv
  have hlen : (List.ofFn v).length = t := List.length_ofFn
  have hget : (List.ofFn v)[s.val]'(by omega) = v s := by simp
  have hfp := List.formPerm_apply_getElem _ hnd s.val (by omega)
  rw [hget] at hfp
  rw [hfp]
  simp only [hlen, List.getElem_ofFn]

/-- Lemma 4.7, part 1: for any even `t ≥ 2` and any `t`-cycle
`C = (v_0, …, v_{t-1})`, the set `A` has cardinality `t`. -/
theorem card_cycleSetA {α : Type*} [DecidableEq α] {t : ℕ} (ht : 2 ≤ t) (heven : Even t)
    {C : Equiv.Perm α} {v : Fin t → α} (hv : Function.Injective v)
    (hC : ∀ s : Fin t, C (v s) = v ⟨(s.val + 1) % t, Nat.mod_lt _ (by omega)⟩) :
    (cycleSetA t C v).card = t := by
  rcases heven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have htpos : 0 < m + m := by omega
  unfold cycleSetA
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro s₁ s₂ hEq
  dsimp only at hEq
  rw [cycle_pow_apply htpos hC, cycle_pow_apply htpos hC] at hEq
  have hmod : (s₁.val + cycleExpA (m + m) s₁.val) % (m + m) =
      (s₂.val + cycleExpA (m + m) s₂.val) % (m + m) := congrArg Fin.val (hv hEq)
  have hsimp : ∀ s : Fin (m + m),
      (s.val + cycleExpA (m + m) s.val) % (m + m) = (2 * m - 2 + (2 * m - s.val)) % (m + m) := by
    intro s
    unfold cycleExpA
    have hhalf : (m + m) / 2 = m := by omega
    rw [hhalf]
    split_ifs with hs
    · have h1 : s.val + (m + m - 2 - 2 * s.val) + (m + m) =
          2 * m - 2 + (2 * m - s.val) := by omega
      rw [← Nat.add_mod_right (s.val + (m + m - 2 - 2 * s.val)) (m + m), h1]
    · have h1 : s.val + (m + m - 2 - 2 * (s.val - m)) =
          2 * m - 2 + (2 * m - s.val) := by omega
      rw [h1]
  rw [hsimp s₁, hsimp s₂] at hmod
  have hmeq : (2 * m - 2 + (2 * m - s₁.val)) ≡ (2 * m - 2 + (2 * m - s₂.val)) [MOD (m + m)] :=
    hmod
  have hcancel : (2 * m - s₁.val) ≡ (2 * m - s₂.val) [MOD (m + m)] :=
    Nat.ModEq.add_left_cancel' (2 * m - 2) hmeq
  have hval : s₁.val = s₂.val := by
    by_cases hs₁ : s₁.val = 0 <;> by_cases hs₂ : s₂.val = 0
    · omega
    · have h1 : (2 * m - s₁.val) % (m + m) = 0 := by
        have : 2 * m - s₁.val = m + m := by omega
        rw [this, Nat.mod_self]
      have h2 : (2 * m - s₂.val) % (m + m) = 2 * m - s₂.val :=
        Nat.mod_eq_of_lt (by omega)
      change (2 * m - s₁.val) % (m + m) = (2 * m - s₂.val) % (m + m) at hcancel
      rw [h1, h2] at hcancel
      omega
    · have h1 : (2 * m - s₁.val) % (m + m) = 2 * m - s₁.val :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (2 * m - s₂.val) % (m + m) = 0 := by
        have : 2 * m - s₂.val = m + m := by omega
        rw [this, Nat.mod_self]
      change (2 * m - s₁.val) % (m + m) = (2 * m - s₂.val) % (m + m) at hcancel
      rw [h1, h2] at hcancel
      omega
    · have h1 : (2 * m - s₁.val) % (m + m) = 2 * m - s₁.val :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (2 * m - s₂.val) % (m + m) = 2 * m - s₂.val :=
        Nat.mod_eq_of_lt (by omega)
      change (2 * m - s₁.val) % (m + m) = (2 * m - s₂.val) % (m + m) at hcancel
      rw [h1, h2] at hcancel
      omega
  exact Fin.ext hval

/-- Lemma 4.7, sharp characterization for set `B`:
for any even `t ≥ 2` and any `t`-cycle `C = (v_0, …, v_{t-1})`, `|B| = t` iff `¬ (3 ∣ t)`.
(The original paper omitted the hypothesis `¬ (3 ∣ t)`; see `cycleSetB_counterexample_six`.) -/
theorem card_cycleSetB_iff {α : Type*} [DecidableEq α] {t : ℕ} (ht : 2 ≤ t) (heven : Even t)
    {C : Equiv.Perm α} {v : Fin t → α} (hv : Function.Injective v)
    (hC : ∀ s : Fin t, C (v s) = v ⟨(s.val + 1) % t, Nat.mod_lt _ (by omega)⟩) :
    (cycleSetB t C v).card = t ↔ ¬ (3 ∣ t) := by
  rcases heven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have htpos : 0 < m + m := by omega
  have hsimp : ∀ s : Fin (m + m),
      (s.val + cycleExpB (m + m) s.val) % (m + m) = (3 * s.val) % (m + m) := by
    intro s
    unfold cycleExpB
    have hhalf : (m + m) / 2 = m := by omega
    rw [hhalf]
    split_ifs with hs
    · congr 1; omega
    · have h1 : s.val + 2 * (s.val - m) + (m + m) = 3 * s.val := by omega
      rw [← Nat.add_mod_right (s.val + 2 * (s.val - m)) (m + m), h1]
  have hcard_iff : (cycleSetB (m + m) C v).card = m + m ↔
      Function.Injective (fun s : Fin (m + m) ↦ (C ^ cycleExpB (m + m) s.val) (v s)) := by
    unfold cycleSetB
    constructor
    · intro hcard
      have hcard' : (Finset.univ.image
          (fun s : Fin (m + m) ↦ (C ^ cycleExpB (m + m) s.val) (v s))).card =
          (Finset.univ : Finset (Fin (m + m))).card := by
        simpa using hcard
      exact fun s₁ s₂ hEq ↦
        (Finset.card_image_iff.mp hcard') (Finset.mem_univ s₁) (Finset.mem_univ s₂) hEq
    · intro hinj
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [hcard_iff]
  constructor
  · intro hinj hdvd
    rcases hdvd with ⟨d, hd⟩
    have hd_pos : 0 < d := by omega
    have hd_lt : d < m + m := by omega
    let s0 : Fin (m + m) := ⟨0, htpos⟩
    let sd : Fin (m + m) := ⟨d, hd_lt⟩
    have hEq : (C ^ cycleExpB (m + m) s0.val) (v s0) = (C ^ cycleExpB (m + m) sd.val) (v sd) := by
      rw [cycle_pow_apply htpos hC, cycle_pow_apply htpos hC]
      congr 1
      apply Fin.ext
      dsimp only
      rw [hsimp s0, hsimp sd]
      have h3d : 3 * d = m + m := by omega
      simp [s0, sd, h3d]
    have hs : s0 = sd := hinj hEq
    have : 0 = d := congrArg Fin.val hs
    omega
  · intro hndvd s₁ s₂ hEq
    dsimp only at hEq
    rw [cycle_pow_apply htpos hC, cycle_pow_apply htpos hC] at hEq
    have hmod : (3 * s₁.val) % (m + m) = (3 * s₂.val) % (m + m) := by
      have h := congrArg Fin.val (hv hEq)
      dsimp only at h
      rwa [hsimp s₁, hsimp s₂] at h
    have hcop : Nat.Coprime 3 (m + m) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hndvd
    have hmod_eq : (3 * s₁.val : ℕ) ≡ (3 * s₂.val : ℕ) [MOD (m + m)] := hmod
    have hs_mod : s₁.val ≡ s₂.val [MOD (m + m)] :=
      Nat.ModEq.cancel_left_of_coprime hcop.symm hmod_eq
    have hlt₁ : s₁.val % (m + m) = s₁.val := Nat.mod_eq_of_lt s₁.isLt
    have hlt₂ : s₂.val % (m + m) = s₂.val := Nat.mod_eq_of_lt s₂.isLt
    exact Fin.ext (by rw [← hlt₁, ← hlt₂]; exact hs_mod)

/-- Corollary of Lemma 4.7 for powers of `2`: when `t = 2^n` (`n ≥ 1`), `|B| = t`. -/
theorem card_cycleSetB_two_pow {α : Type*} [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    {C : Equiv.Perm α} {v : Fin (2 ^ n) → α} (hv : Function.Injective v)
    (hC : ∀ s : Fin (2 ^ n), C (v s) = v ⟨(s.val + 1) % (2 ^ n), Nat.mod_lt _ (by positivity)⟩) :
    (cycleSetB (2 ^ n) C v).card = 2 ^ n := by
  have ht : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have heven : Even (2 ^ n) := by
    refine ⟨2 ^ (n - 1), ?_⟩
    have h1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    omega
  rw [card_cycleSetB_iff ht heven hv hC]
  intro hdvd
  have h3dvd2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
  omega

/-- Concrete counterexample to the unrestricted statement of Lemma 4.7:
over the genuine finite field `ZMod 7` (`q = 7`), with even `t = 6` (`2 ≤ 6 ≤ 7`) and the
`6`-cycle `C = (0, 1, 2, 3, 4, 5)` on `ZMod 7`, we have `|A| = 6` but `|B| = 2 ≠ 6`. -/
theorem cycleSetB_counterexample_six :
    let v : Fin 6 → ZMod 7 := fun i ↦ (i.val : ZMod 7)
    let C : Equiv.Perm (ZMod 7) := (List.ofFn v).formPerm
    (∀ s : Fin 6, C (v s) = v ⟨(s.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) ∧
      (cycleSetA 6 C v).card = 6 ∧
      (cycleSetB 6 C v).card = 2 ∧
      (cycleSetB 6 C v).card ≠ 6 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let v : Fin 6 → ZMod 7 := fun i ↦ (i.val : ZMod 7)
  let C : Equiv.Perm (ZMod 7) := (List.ofFn v).formPerm
  have hv : Function.Injective v := by
    intro a b h
    have hval : a.val % 7 = b.val % 7 := by
      have := congrArg ZMod.val h
      simpa [v, ZMod.val_natCast] using this
    exact Fin.ext (by omega)
  have hC : ∀ s : Fin 6, C (v s) = v ⟨(s.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ :=
    fun s ↦ formPerm_ofFn_apply (by omega) hv s
  have hA : (cycleSetA 6 C v).card = 6 :=
    card_cycleSetA (by omega) ⟨3, rfl⟩ hv hC
  have hB_eq : cycleSetB 6 C v = {v 0, v 3} := by
    ext x
    simp only [cycleSetB, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨s, rfl⟩
      rw [cycle_pow_apply (by omega) hC]
      fin_cases s <;> simp [cycleExpB]
    · rintro (rfl | rfl)
      · exact ⟨0, by rw [cycle_pow_apply (by omega) hC]; simp [cycleExpB]⟩
      · exact ⟨1, by rw [cycle_pow_apply (by omega) hC]; simp [cycleExpB]⟩
  have hv03 : v 0 ≠ v 3 := fun h ↦ by
    have := hv h
    exact absurd this (by decide)
  have hB : (cycleSetB 6 C v).card = 2 := by
    rw [hB_eq, Finset.card_pair hv03]
  refine ⟨hC, hA, hB, ?_⟩
  rw [hB]
  decide

end Lemma45

section TwoCycleInfra

/-- Given a bijection `ψ : Fin 2 × Fin t ≃ Fin (2 * t)`, `twoCyclePerm ψ` is the permutation
rotating each of the two length-`t` cycles by `+1 mod t`. -/
def twoCyclePerm {t : ℕ} (ht : 0 < t) (ψ : Fin 2 × Fin t ≃ Fin (2 * t)) :
    Equiv.Perm (Fin (2 * t)) :=
  ψ.permCongr
    { toFun := fun ⟨r, p⟩ ↦ ⟨r, ⟨(p.val + 1) % t, Nat.mod_lt _ ht⟩⟩
      invFun := fun ⟨r, p⟩ ↦ ⟨r, ⟨(p.val + t - 1) % t, Nat.mod_lt _ ht⟩⟩
      left_inv := by
        rintro ⟨r, p⟩
        ext
        · rfl
        · dsimp only
          have hp := p.isLt
          by_cases h : p.val + 1 < t
          · rw [Nat.mod_eq_of_lt h]
            have : p.val + 1 + t - 1 = p.val + t := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
          · have hp1 : p.val + 1 = t := by omega
            rw [hp1, Nat.mod_self]
            have : 0 + t - 1 = p.val := by omega
            rw [this, Nat.mod_eq_of_lt hp]
      right_inv := by
        rintro ⟨r, p⟩
        ext
        · rfl
        · dsimp only
          have hp := p.isLt
          by_cases h : p.val = 0
          · have h1 : (p.val + t - 1) % t = t - 1 := by
              rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have h2 : t - 1 + 1 = t := by omega
            rw [h2, Nat.mod_self, h]
          · have h1 : (p.val + t - 1) % t = p.val - 1 := by
              have : p.val + t - 1 = (p.val - 1) + t := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have h2 : p.val - 1 + 1 = p.val := by omega
            rw [h2, Nat.mod_eq_of_lt hp] }

lemma twoCyclePerm_apply {t : ℕ} (ht : 0 < t) (ψ : Fin 2 × Fin t ≃ Fin (2 * t))
    (r : Fin 2) (p : Fin t) :
    twoCyclePerm ht ψ (ψ (r, p)) = ψ (r, ⟨(p.val + 1) % t, Nat.mod_lt _ ht⟩) := by
  simp [twoCyclePerm, Equiv.permCongr_apply]

lemma twoCyclePerm_pow_apply {t : ℕ} (ht : 0 < t) (ψ : Fin 2 × Fin t ≃ Fin (2 * t))
    (k : ℕ) (r : Fin 2) (p : Fin t) :
    (twoCyclePerm ht ψ ^ k) (ψ (r, p)) = ψ (r, ⟨(p.val + k) % t, Nat.mod_lt _ ht⟩) := by
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt p.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, twoCyclePerm_apply]
    congr 1
    ext
    · rfl
    · simp only [Nat.mod_add_mod, Nat.add_assoc]

lemma twoCyclePerm_pow_eq_one {t : ℕ} (ht : 0 < t) (ψ : Fin 2 × Fin t ≃ Fin (2 * t)) :
    twoCyclePerm ht ψ ^ t = 1 := by
  ext x
  obtain ⟨⟨r, p⟩, rfl⟩ := ψ.surjective x
  rw [twoCyclePerm_pow_apply, Equiv.Perm.one_apply]
  have hp : (⟨(p.val + t) % t, Nat.mod_lt _ ht⟩ : Fin t) = p := by
    apply Fin.ext
    dsimp only
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  rw [hp]

lemma orderOf_twoCyclePerm {t : ℕ} (ht : 0 < t) (ψ : Fin 2 × Fin t ≃ Fin (2 * t)) :
    orderOf (twoCyclePerm ht ψ) = t := by
  have hle : orderOf (twoCyclePerm ht ψ) ≤ t :=
    Nat.le_of_dvd ht (orderOf_dvd_of_pow_eq_one (twoCyclePerm_pow_eq_one ht ψ))
  have hpos : 0 < orderOf (twoCyclePerm ht ψ) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨t, ht, twoCyclePerm_pow_eq_one ht ψ⟩)
  by_contra hne
  have hlt : orderOf (twoCyclePerm ht ψ) < t := lt_of_le_of_ne hle hne
  have hpow : twoCyclePerm ht ψ ^ orderOf (twoCyclePerm ht ψ) = 1 := pow_orderOf_eq_one _
  have h1 := Equiv.Perm.congr_fun hpow (ψ (0, ⟨0, ht⟩))
  rw [twoCyclePerm_pow_apply, Equiv.Perm.one_apply] at h1
  have h2 := congrArg (fun z : Fin 2 × Fin t ↦ z.2.val) (ψ.injective h1)
  dsimp only at h2
  rw [zero_add, Nat.mod_eq_of_lt hlt] at h2
  omega

lemma twoCyclePerm_pow_no_fixed_pt {t : ℕ} (ht : 0 < t) (ψ : Fin 2 × Fin t ≃ Fin (2 * t))
    {j : ℕ} (hj0 : 0 < j) (hjt : j < t) (x : Fin (2 * t)) :
    (twoCyclePerm ht ψ ^ j) x ≠ x := by
  obtain ⟨⟨r, p⟩, rfl⟩ := ψ.surjective x
  rw [twoCyclePerm_pow_apply]
  intro hEq
  have h2 := congrArg (fun z : Fin 2 × Fin t ↦ z.2.val) (ψ.injective hEq)
  dsimp only at h2
  have hp := p.isLt
  by_cases hlt : p.val + j < t
  · rw [Nat.mod_eq_of_lt hlt] at h2; omega
  · have hmod : (p.val + j) % t = p.val + j - t := by
      have hsub : p.val + j = (p.val + j - t) + t := by omega
      have hlt' : p.val + j - t < t := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
    rw [hmod] at h2; omega

/-- `twoCyclePerm ht ψ` equals the product of the two disjoint cycles `(ψ(0,0), …, ψ(0,t-1))`
and `(ψ(1,0), …, ψ(1,t-1))`. -/
theorem twoCyclePerm_eq_formPerm_mul {t : ℕ} (ht : 0 < t) (ψ : Fin 2 × Fin t ≃ Fin (2 * t)) :
    twoCyclePerm ht ψ =
      (List.ofFn (fun p : Fin t ↦ ψ (0, p))).formPerm *
        (List.ofFn (fun p : Fin t ↦ ψ (1, p))).formPerm := by
  ext x
  obtain ⟨⟨r, p⟩, rfl⟩ := ψ.surjective x
  rw [twoCyclePerm_apply, Equiv.Perm.mul_apply]
  have hnd0 : Function.Injective (fun q : Fin t ↦ ψ (0, q)) :=
    fun q₁ q₂ h ↦ congrArg Prod.snd (ψ.injective h)
  have hnd1 : Function.Injective (fun q : Fin t ↦ ψ (1, q)) :=
    fun q₁ q₂ h ↦ congrArg Prod.snd (ψ.injective h)
  fin_cases r
  · have hnotmem : ψ (0, p) ∉ List.ofFn (fun q : Fin t ↦ ψ (1, q)) := by
      rw [List.mem_ofFn]
      rintro ⟨q, hq⟩
      have h01 : (1 : Fin 2) = 0 := congrArg Prod.fst (ψ.injective hq)
      exact absurd h01 (by decide)
    have hfp1 : (List.ofFn (fun q : Fin t ↦ ψ (1, q))).formPerm (ψ (0, p)) = ψ (0, p) :=
      List.formPerm_apply_of_notMem hnotmem
    have hfp0 : (List.ofFn (fun q : Fin t ↦ ψ (0, q))).formPerm (ψ (0, p)) =
        ψ (0, ⟨(p.val + 1) % t, Nat.mod_lt _ ht⟩) :=
      formPerm_ofFn_apply ht hnd0 p
    change (ψ (0, ⟨(p.val + 1) % t, Nat.mod_lt _ ht⟩)).val =
      ((List.ofFn (fun q : Fin t ↦ ψ (0, q))).formPerm
        ((List.ofFn (fun q : Fin t ↦ ψ (1, q))).formPerm (ψ (0, p)))).val
    rw [hfp1, hfp0]
  · have hfp1 : (List.ofFn (fun q : Fin t ↦ ψ (1, q))).formPerm (ψ (1, p)) =
        ψ (1, ⟨(p.val + 1) % t, Nat.mod_lt _ ht⟩) :=
      formPerm_ofFn_apply ht hnd1 p
    have hnotmem : ψ (1, ⟨(p.val + 1) % t, Nat.mod_lt _ ht⟩) ∉
        List.ofFn (fun q : Fin t ↦ ψ (0, q)) := by
      rw [List.mem_ofFn]
      rintro ⟨q, hq⟩
      have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst (ψ.injective hq)
      exact absurd h01 (by decide)
    have hfp0 : (List.ofFn (fun q : Fin t ↦ ψ (0, q))).formPerm
        (ψ (1, ⟨(p.val + 1) % t, Nat.mod_lt _ ht⟩)) =
        ψ (1, ⟨(p.val + 1) % t, Nat.mod_lt _ ht⟩) :=
      List.formPerm_apply_of_notMem hnotmem
    change (ψ (1, ⟨(p.val + 1) % t, Nat.mod_lt _ ht⟩)).val =
      ((List.ofFn (fun q : Fin t ↦ ψ (0, q))).formPerm
        ((List.ofFn (fun q : Fin t ↦ ψ (1, q))).formPerm (ψ (1, p)))).val
    rw [hfp1, hfp0]

/-- Commutation power lemma: if `a * b = b ^ s * a`, then `a * b ^ k = b ^ (s * k) * a`. -/
lemma mul_pow_of_comm_rel {G : Type*} [Group G] {a b : G} {s : ℕ}
    (hrel : a * b = b ^ s * a) (k : ℕ) :
    a * b ^ k = b ^ (s * k) * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc a * b ^ (k + 1) = (a * b ^ k) * b := by rw [pow_succ, mul_assoc]
      _ = b ^ (s * k) * (a * b) := by rw [ih, mul_assoc]
      _ = b ^ (s * k) * (b ^ s * a) := by rw [hrel]
      _ = b ^ (s * (k + 1)) * a := by
          rw [← mul_assoc, ← pow_add, mul_add, mul_one]

/-- Commutation relation for `(b ^ j * a) ^ 2` when `a * a = 1` and `a * b = b ^ s * a`. -/
lemma pow_mul_sq_of_comm_rel {G : Type*} [Group G] {a b : G} {s : ℕ}
    (ha2 : a * a = 1) (hrel : a * b = b ^ s * a) (j : ℕ) :
    (b ^ j * a) * (b ^ j * a) = b ^ (j * (1 + s)) := by
  calc (b ^ j * a) * (b ^ j * a) = b ^ j * (a * b ^ j) * a := by group
    _ = b ^ j * (b ^ (s * j) * a) * a := by rw [mul_pow_of_comm_rel hrel j]
    _ = b ^ j * b ^ (s * j) * (a * a) := by group
    _ = b ^ (j * (1 + s)) := by rw [ha2, mul_one, ← pow_add]; congr 1; ring

/-- Complete characterization of the subgroup `G = {b^j * a^i | 0 ≤ j < t, 0 ≤ i ≤ 1}`
generated by an involution `a` swapping the two `t`-cycles of `b = twoCyclePerm ht ψ` and
satisfying `a * b = b ^ s * a`. -/
theorem twoCycleSubgroup_spec {t : ℕ} (ht : 0 < t) (ψ : Fin 2 × Fin t ≃ Fin (2 * t))
    (a : Equiv.Perm (Fin (2 * t))) (s : ℕ)
    (ha2 : a * a = 1)
    (hswap : ∀ r p, (ψ.symm (a (ψ (r, p)))).1 ≠ r)
    (hrel : a * twoCyclePerm ht ψ = twoCyclePerm ht ψ ^ s * a) :
    let b := twoCyclePerm ht ψ
    let G := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin (2 * t))))
    (∀ g : Equiv.Perm (Fin (2 * t)),
      g ∈ G ↔ ∃ (j : Fin t) (i : Fin 2), g = b ^ j.val * a ^ i.val) ∧
    (∀ (j₁ j₂ : Fin t) (i₁ i₂ : Fin 2),
      b ^ j₁.val * a ^ i₁.val = b ^ j₂.val * a ^ i₂.val → j₁ = j₂ ∧ i₁ = i₂) ∧
    Nat.card G = 2 * t ∧
    HasNoNonIdFixedPoints G := by
  intro b G
  have hbt : b ^ t = 1 := twoCyclePerm_pow_eq_one ht ψ
  have hbmod : ∀ n : ℕ, b ^ n = b ^ (n % t) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n t, pow_add, pow_mul, hbt, one_pow, one_mul]
  have ha_inv : a⁻¹ = a := inv_eq_iff_mul_eq_one.mpr ha2
  let S : Set (Equiv.Perm (Fin (2 * t))) :=
    {g | ∃ (j : Fin t) (i : Fin 2), g = b ^ j.val * a ^ i.val}
  have hS_mul : ∀ g₁ ∈ S, ∀ g₂ ∈ S, g₁ * g₂ ∈ S := by
    rintro _ ⟨j₁, i₁, rfl⟩ _ ⟨j₂, i₂, rfl⟩
    fin_cases i₁ <;> fin_cases i₂
    · refine ⟨⟨(j₁.val + j₂.val) % t, Nat.mod_lt _ ht⟩, 0, ?_⟩
      simp [← pow_add, hbmod]
    · refine ⟨⟨(j₁.val + j₂.val) % t, Nat.mod_lt _ ht⟩, 1, ?_⟩
      change b ^ j₁.val * a ^ 0 * (b ^ j₂.val * a ^ 1) =
        b ^ ((j₁.val + j₂.val) % t) * a ^ 1
      rw [pow_zero, mul_one, pow_one, ← mul_assoc, ← pow_add, hbmod]
    · refine ⟨⟨(j₁.val + s * j₂.val) % t, Nat.mod_lt _ ht⟩, 1, ?_⟩
      change b ^ j₁.val * a ^ 1 * (b ^ j₂.val * a ^ 0) =
        b ^ ((j₁.val + s * j₂.val) % t) * a ^ 1
      rw [pow_zero, mul_one, pow_one]
      calc b ^ j₁.val * a * b ^ j₂.val = b ^ j₁.val * (a * b ^ j₂.val) := mul_assoc _ _ _
        _ = b ^ j₁.val * (b ^ (s * j₂.val) * a) := by rw [mul_pow_of_comm_rel hrel]
        _ = b ^ (j₁.val + s * j₂.val) * a := by rw [← mul_assoc, ← pow_add]
        _ = b ^ ((j₁.val + s * j₂.val) % t) * a := by rw [hbmod]
    · refine ⟨⟨(j₁.val + s * j₂.val) % t, Nat.mod_lt _ ht⟩, 0, ?_⟩
      change b ^ j₁.val * a ^ 1 * (b ^ j₂.val * a ^ 1) =
        b ^ ((j₁.val + s * j₂.val) % t) * a ^ 0
      rw [pow_zero, mul_one, pow_one]
      calc b ^ j₁.val * a * (b ^ j₂.val * a) = b ^ j₁.val * (a * b ^ j₂.val) * a := by group
        _ = b ^ j₁.val * (b ^ (s * j₂.val) * a) * a := by rw [mul_pow_of_comm_rel hrel]
        _ = (b ^ j₁.val * b ^ (s * j₂.val)) * (a * a) := by group
        _ = b ^ ((j₁.val + s * j₂.val) % t) := by rw [← pow_add, ha2, mul_one, hbmod]
  have hS_inv : ∀ g ∈ S, g⁻¹ ∈ S := by
    rintro _ ⟨j, i, rfl⟩
    fin_cases i
    · refine ⟨⟨(t - j.val) % t, Nat.mod_lt _ ht⟩, 0, ?_⟩
      change (b ^ j.val * a ^ 0)⁻¹ = b ^ ((t - j.val) % t) * a ^ 0
      rw [pow_zero, mul_one, mul_one, inv_eq_iff_mul_eq_one, ← pow_add]
      have hdiv : (j.val + (t - j.val) % t) % t = 0 := by
        rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt j.isLt), Nat.mod_self]
      rw [hbmod, hdiv, pow_zero]
    · refine ⟨⟨(s * (t - j.val)) % t, Nat.mod_lt _ ht⟩, 1, ?_⟩
      change (b ^ j.val * a ^ 1)⁻¹ = b ^ ((s * (t - j.val)) % t) * a ^ 1
      rw [pow_one]
      have hjb : (b ^ j.val)⁻¹ = b ^ (t - j.val) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt j.isLt), hbt]
      calc (b ^ j.val * a)⁻¹ = a⁻¹ * (b ^ j.val)⁻¹ := mul_inv_rev _ _
        _ = a * b ^ (t - j.val) := by rw [ha_inv, hjb]
        _ = b ^ (s * (t - j.val)) * a := mul_pow_of_comm_rel hrel _
        _ = b ^ ((s * (t - j.val)) % t) * a := by rw [hbmod]
  let H : Subgroup (Equiv.Perm (Fin (2 * t))) :=
    { carrier := S
      one_mem' := ⟨⟨0, ht⟩, 0, by simp⟩
      mul_mem' := fun hg₁ hg₂ ↦ hS_mul _ hg₁ _ hg₂
      inv_mem' := fun hg ↦ hS_inv _ hg }
  have hGH : G = H := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact ⟨⟨0, ht⟩, 1, by simp⟩
      · exact ⟨⟨1 % t, Nat.mod_lt _ ht⟩, 0, by simp [← hbmod]⟩
    · rintro g ⟨j, i, rfl⟩
      have haG : a ∈ G := Subgroup.subset_closure (Set.mem_insert a _)
      have hbG : b ∈ G := Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b))
      exact G.mul_mem (G.pow_mem hbG j.val) (G.pow_mem haG i.val)
  have hmemG : ∀ g, g ∈ G ↔ ∃ (j : Fin t) (i : Fin 2), g = b ^ j.val * a ^ i.val := by
    intro g; rw [hGH]; rfl
  have hb_cyc : ∀ (j : ℕ) (r : Fin 2) (p : Fin t),
      (ψ.symm ((b ^ j) (ψ (r, p)))).1 = r := by
    intro j r p
    rw [twoCyclePerm_pow_apply, Equiv.symm_apply_apply]
  have hba_cyc : ∀ (j : ℕ) (r : Fin 2) (p : Fin t),
      (ψ.symm ((b ^ j * a) (ψ (r, p)))).1 ≠ r := by
    intro j r p
    rw [Equiv.Perm.mul_apply]
    set z := ψ.symm (a (ψ (r, p)))
    have hz : a (ψ (r, p)) = ψ z := (Equiv.apply_symm_apply ψ _).symm
    rw [hz, twoCyclePerm_pow_apply, Equiv.symm_apply_apply]
    exact hswap r p
  have hunique : ∀ (j₁ j₂ : Fin t) (i₁ i₂ : Fin 2),
      b ^ j₁.val * a ^ i₁.val = b ^ j₂.val * a ^ i₂.val → j₁ = j₂ ∧ i₁ = i₂ := by
    intro j₁ j₂ i₁ i₂ hEq
    have hi : i₁ = i₂ := by
      fin_cases i₁ <;> fin_cases i₂
      · rfl
      · exfalso
        have h1 := congrArg (fun g : Equiv.Perm (Fin (2 * t)) ↦
          (ψ.symm (g (ψ (0, ⟨0, ht⟩)))).1) hEq
        simp only [pow_zero, mul_one, pow_one] at h1
        rw [hb_cyc] at h1
        exact hba_cyc j₂.val 0 ⟨0, ht⟩ h1.symm
      · exfalso
        have h1 := congrArg (fun g : Equiv.Perm (Fin (2 * t)) ↦
          (ψ.symm (g (ψ (0, ⟨0, ht⟩)))).1) hEq
        simp only [pow_zero, mul_one, pow_one] at h1
        rw [hb_cyc] at h1
        exact hba_cyc j₁.val 0 ⟨0, ht⟩ h1
      · rfl
    subst hi
    refine ⟨?_, rfl⟩
    have hbj : b ^ j₁.val = b ^ j₂.val := mul_right_cancel hEq
    have h1 := Equiv.Perm.congr_fun hbj (ψ (0, ⟨0, ht⟩))
    rw [twoCyclePerm_pow_apply, twoCyclePerm_pow_apply] at h1
    have h2 := congrArg (fun z : Fin 2 × Fin t ↦ z.2.val) (ψ.injective h1)
    dsimp only at h2
    rw [zero_add, zero_add, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at h2
    exact Fin.ext h2
  have hcard : Nat.card G = 2 * t := by
    let φ : Fin t × Fin 2 ≃ G :=
      Equiv.ofBijective
        (fun p ↦ ⟨b ^ p.1.val * a ^ p.2.val, (hmemG _).mpr ⟨p.1, p.2, rfl⟩⟩)
        ⟨fun p₁ p₂ h ↦ by
          have := hunique p₁.1 p₂.1 p₁.2 p₂.2 (congrArg Subtype.val h)
          exact Prod.ext this.1 this.2,
         fun ⟨g, hg⟩ ↦ by
          rcases (hmemG g).mp hg with ⟨j, i, rfl⟩
          exact ⟨(j, i), rfl⟩⟩
    rw [← Nat.card_congr φ, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hfp : HasNoNonIdFixedPoints G := by
    rw [hasNoNonIdFixedPoints_iff]
    intro g hg hne x
    rcases (hmemG g).mp hg with ⟨j, i, rfl⟩
    fin_cases i
    · simp only [pow_zero, mul_one] at hne ⊢
      have hj0 : 0 < j.val := by
        by_contra h0
        have hj : j.val = 0 := by omega
        exact hne (by simp [hj])
      exact twoCyclePerm_pow_no_fixed_pt ht ψ hj0 j.isLt x
    · simp only [pow_one]
      obtain ⟨⟨r, p⟩, rfl⟩ := ψ.surjective x
      intro hfix
      have h1 := congrArg (fun z : Fin (2 * t) ↦ (ψ.symm z).1) hfix
      rw [Equiv.symm_apply_apply] at h1
      exact hba_cyc j.val r p h1
  exact ⟨hmemG, hunique, hcard, hfp⟩

/-- Helper for Theorems 4.8, 4.9, and 4.10: if `h : Equiv.Perm (Fin (2 * t))` satisfies
`h x = (b ^ (e x).val * a ^ (u x).val) x` where `x ↦ (e x, u x)` is bijective into
`Fin t × Fin 2` and `G = Subgroup.closure {a, b}` is fixed-point-free of order `2 * t`,
then `h` intersects every element of `G` simply. -/
theorem intersectsSimply_of_piecewise_twoCycle {t : ℕ} (ht : 0 < t)
    (ψ : Fin 2 × Fin t ≃ Fin (2 * t))
    (a : Equiv.Perm (Fin (2 * t))) (s : ℕ)
    (ha2 : a * a = 1)
    (hswap : ∀ r p, (ψ.symm (a (ψ (r, p)))).1 ≠ r)
    (hrel : a * twoCyclePerm ht ψ = twoCyclePerm ht ψ ^ s * a)
    (h : Equiv.Perm (Fin (2 * t)))
    (e : Fin (2 * t) → Fin t) (u : Fin (2 * t) → Fin 2)
    (hspec : ∀ x, h x = (twoCyclePerm ht ψ ^ (e x).val * a ^ (u x).val) x)
    (hbij : Function.Bijective (fun x ↦ (e x, u x))) :
    ∀ g ∈ Subgroup.closure ({a, twoCyclePerm ht ψ} : Set (Equiv.Perm (Fin (2 * t)))),
      IntersectsSimply h g := by
  have ⟨hmemG, hunique, _, hfp⟩ := twoCycleSubgroup_spec ht ψ a s ha2 hswap hrel
  set b := twoCyclePerm ht ψ
  set G := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin (2 * t))))
  intro g hg
  rcases (hmemG g).mp hg with ⟨j, i, rfl⟩
  rw [intersectsSimply_iff_existsUnique]
  rcases hbij.2 (j, i) with ⟨x₀, hx₀⟩
  have he₀ : e x₀ = j := congrArg Prod.fst hx₀
  have hu₀ : u x₀ = i := congrArg Prod.snd hx₀
  refine ⟨x₀, ?_, ?_⟩
  · dsimp only
    rw [hspec x₀, he₀, hu₀]
  · intro x hx
    rw [hspec x] at hx
    have hg₁ : b ^ (e x).val * a ^ (u x).val ∈ G := (hmemG _).mpr ⟨e x, u x, rfl⟩
    have hg₂ : b ^ j.val * a ^ i.val ∈ G := (hmemG _).mpr ⟨j, i, rfl⟩
    have hdiff : (b ^ (e x).val * a ^ (u x).val)⁻¹ * (b ^ j.val * a ^ i.val) = 1 := by
      by_contra hne
      have hfix : ((b ^ (e x).val * a ^ (u x).val)⁻¹ * (b ^ j.val * a ^ i.val)) x = x := by
        rw [Equiv.Perm.mul_apply, ← hx, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact (hasNoNonIdFixedPoints_iff.mp hfp) _ (G.mul_mem (G.inv_mem hg₁) hg₂) hne x hfix
    have hEqPerm : b ^ (e x).val * a ^ (u x).val = b ^ j.val * a ^ i.val := by
      have := mul_eq_one_iff_inv_eq.mp hdiff
      simpa using this
    have ⟨he, hu⟩ := hunique (e x) j (u x) i hEqPerm
    exact hbij.1 (by rw [hx₀]; exact Prod.ext he hu)

end TwoCycleInfra

end

end Papers.arxiv_2408_03382
