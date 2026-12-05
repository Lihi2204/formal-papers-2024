module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)",
   arXiv:2404.07828, https://arxiv.org/abs/2404.07828, DOI: https://doi.org/10.4204/EPTCS.406.4.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07828.ZXCalculus

import Mathlib.Tactic.FinCases

/-!
# Derived Clifford ZX-Calculus Rules and the Hopf Law

This module derives standard consequences of the 7 Clifford ZX rules in `CliffordZXEq`
(`Papers.arxiv_2404_07828.ZXCalculus`), including:

* Wire-rewiring helpers (`wire_finCongr_refl`, `id_tens_id`, `hadamardLayer_add`,
  `hadamardLayer_cancel`).
* Colour-reversed spider rules (`xSpider_id`, `xSpider_period`, `xSpider_perm`, `xSpider_fuse`,
  `xCap_eq_zCap`, `xCup_eq_zCup`, `zSpider_comp_zSpider`, `xSpider_comp_xSpider`).
* **The Hopf law (`hopf`)**: `xSpider 2 1 0 ∘ zSpider 1 2 0 ≈ xSpider 0 1 0 ∘ zSpider 1 0 0`,
  derived directly from the 7 Clifford rules.
* **Euler / `π/2` identities** (`xState_neg_pi_half`, `xGate_neg_pi_half_eq_z_h_z`,
  `zState_copy_x`, `zEffect_copy_x`) used in scalable ZX and diagonal Clifford completeness.
-/

public section

namespace Papers.arxiv_2404_07828

namespace ZXDiagram

open Real

/-! ### 1. Wire-routing and identity helpers -/

theorem CliffordZXEq.wire_inv_left {m n : ℕ} (e : Fin m ≃ Fin n) :
    CliffordZXEq (comp (wire e.symm) (wire e)) (id m) := by
  refine CliffordZXEq.trans (CliffordZXEq.wire_comp e e.symm) ?_
  have h : e.trans e.symm = Equiv.refl (Fin m) := Equiv.self_trans_symm e
  rw [h]; exact CliffordZXEq.refl _

theorem CliffordZXEq.wire_inv_right {m n : ℕ} (e : Fin m ≃ Fin n) :
    CliffordZXEq (comp (wire e) (wire e.symm)) (id n) := by
  refine CliffordZXEq.trans (CliffordZXEq.wire_comp e.symm e) ?_
  have h : e.symm.trans e = Equiv.refl (Fin n) := Equiv.symm_trans_self e
  rw [h]; exact CliffordZXEq.refl _

theorem CliffordZXEq.id_tens_id (a b : ℕ) :
    CliffordZXEq (tens (id a) (id b)) (id (a + b)) := by
  have hw := CliffordZXEq.wire_tens (Equiv.refl (Fin a)) (Equiv.refl (Fin b))
  rw [finAddCongr_refl] at hw
  exact hw

theorem CliffordZXEq.tens_zero_left_id {m n : ℕ} (f : ZXDiagram m n) :
    CliffordZXEq
      (comp (wire (finCongr (Nat.zero_add n))) (tens (id 0) f))
      (comp f (wire (finCongr (Nat.zero_add m)))) :=
  CliffordZXEq.tens_zero_left f

theorem CliffordZXEq.hadamardLayer_one :
    CliffordZXEq (hadamardLayer 1) hadamard := by
  change CliffordZXEq (tens (id 0) hadamard) hadamard
  have he := CliffordZXEq.tens_zero_left hadamard
  have h0 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
  rw [h0] at he
  exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
    (CliffordZXEq.trans he (CliffordZXEq.comp_id _))

/-- `hadamardLayer n ∘ hadamardLayer n ≈ id n`. -/
theorem CliffordZXEq.hadamardLayer_cancel (n : ℕ) :
    CliffordZXEq (comp (hadamardLayer n) (hadamardLayer n)) (id n) := by
  induction n with
  | zero => exact CliffordZXEq.id_comp _
  | succ n ih =>
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_cong ih CliffordZXEq.hadamard_cancel) ?_
    exact CliffordZXEq.id_tens_id n 1

/-- `hadamardLayer (a + b) ≈ tens (hadamardLayer a) (hadamardLayer b)`. -/
theorem CliffordZXEq.hadamardLayer_add (a b : ℕ) :
    CliffordZXEq (hadamardLayer (a + b)) (tens (hadamardLayer a) (hadamardLayer b)) := by
  induction b with
  | zero =>
    have h0 := CliffordZXEq.tens_zero_right (hadamardLayer a)
    have he : finCongr (Nat.add_zero a) = Equiv.refl (Fin a) := by ext i; rfl
    rw [he] at h0
    exact CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans h0 (CliffordZXEq.comp_id _)))
  | succ b ih =>
    have hstep : CliffordZXEq (tens (hadamardLayer (a + b)) hadamard)
        (tens (tens (hadamardLayer a) (hadamardLayer b)) hadamard) :=
      CliffordZXEq.tens_cong ih (CliffordZXEq.refl _)
    have hassoc := CliffordZXEq.tens_assoc (hadamardLayer a) (hadamardLayer b) hadamard
    have he : finCongr (Nat.add_assoc a b 1) = Equiv.refl (Fin (a + b + 1)) := by ext i; rfl
    rw [he] at hassoc
    refine CliffordZXEq.trans hstep ?_
    exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans hassoc (CliffordZXEq.comp_id _))

/-- Hadamard layers commute past any wire bijection `wire e`. -/
theorem CliffordZXEq.hadamardLayer_wire {m n : ℕ} (e : Fin m ≃ Fin n) :
    CliffordZXEq (comp (hadamardLayer n) (wire e)) (comp (wire e) (hadamardLayer m)) := by
  have hm : m = n := by
    have := Fintype.card_congr e
    simpa using this
  subst hm
  -- Every `e : Equiv.Perm (Fin m)` is a product of transpositions; or prove by induction on `m`!
  -- Actually, let's prove for `Equiv.swap i j` first, or use `zSpider`/`xSpider`?
  -- Wait: `hadamardLayer` is symmetric under wire permutations via `tens_swap`!
  -- Let's prove `comp (hadamardLayer m) (wire (Equiv.swap i j)) ≈ comp (wire (Equiv.swap i j))
  -- (hadamardLayer m)`
  -- and lift via `Equiv.Perm.swap_induction_on`!
  -- Even simpler: prove `comp (hadamardLayer m) (wire e) ≈ comp (wire e) (hadamardLayer m)`
  -- by `Equiv.Perm.swap_induction_on` on `e`! Wait: adjacent transpositions generate `Perm (Fin m)`
  -- and any transposition `swap i j` is conjugate to adjacent, or we just decompose `m = k + 1 + 1
  -- + l`!
  -- Wait: for `k` arbitrary, let's show `swap_adj k`: `swap ⟨k, _⟩ ⟨k+1, _⟩` commutes with
  -- `hadamardLayer m`!
  have hadj : ∀ (k : ℕ) (hk : k + 1 < m),
      CliffordZXEq
        (comp (hadamardLayer m) (wire (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)))
        (comp (wire (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)) (hadamardLayer m)) := by
    intro k hk
    -- Split `m = k + 2 + (m - (k + 2))`
    have hm_eq : k + 2 + (m - (k + 2)) = m := by omega
    let r : ℕ := m - (k + 2)
    have hswap2 :
        CliffordZXEq (comp (wire (blockSwap 1 1)) (tens hadamard hadamard))
          (comp (tens hadamard hadamard) (wire (blockSwap 1 1))) :=
      CliffordZXEq.tens_swap hadamard hadamard
    have hH2 : CliffordZXEq (hadamardLayer 2) (tens hadamard hadamard) := by
      refine CliffordZXEq.trans (CliffordZXEq.hadamardLayer_add 1 1) ?_
      exact CliffordZXEq.tens_cong CliffordZXEq.hadamardLayer_one CliffordZXEq.hadamardLayer_one
    have hswap_H2 :
        CliffordZXEq (comp (hadamardLayer 2) (wire (blockSwap 1 1)))
          (comp (wire (blockSwap 1 1)) (hadamardLayer 2)) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong hH2 (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm hswap2) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm hH2)
    have hmid :
        CliffordZXEq
          (comp (tens (tens (hadamardLayer k) (hadamardLayer 2)) (hadamardLayer r))
            (tens (tens (id k) (wire (blockSwap 1 1))) (id r)))
          (comp (tens (tens (id k) (wire (blockSwap 1 1))) (id r))
            (tens (tens (hadamardLayer k) (hadamardLayer 2)) (hadamardLayer r))) := by
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
      refine CliffordZXEq.tens_cong ?_ ?_
      · refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
        refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
        exact CliffordZXEq.tens_cong
          (CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
          hswap_H2
      · exact CliffordZXEq.trans (CliffordZXEq.comp_id _)
          (CliffordZXEq.symm (CliffordZXEq.id_comp _))
    have hwire_eq :
        CliffordZXEq
          (comp (wire (finCongr hm_eq))
            (comp (tens (tens (id k) (wire (blockSwap 1 1))) (id r))
              (wire (finCongr hm_eq).symm)))
          (wire (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)) := by
      refine CliffordZXEq.trans
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.comp_cong
            (CliffordZXEq.trans
              (CliffordZXEq.tens_cong (CliffordZXEq.wire_tens _ _) (CliffordZXEq.refl _))
              (CliffordZXEq.wire_tens _ _))
            (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_comp _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.wire_comp _ _) ?_
      have heq :
          (((finCongr hm_eq).symm.trans
            (finAddCongr (finAddCongr (Equiv.refl (Fin k)) (blockSwap 1 1))
              (Equiv.refl (Fin r)))).trans
            (finCongr hm_eq)) =
          Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        ext ⟨i, hi⟩
        simp only [Equiv.trans_apply, finCongr_apply, finCongr_symm, Fin.cast_mk]
        by_cases h1 : i < k
        · have hne1 : (⟨i, hi⟩ : Fin m) ≠ ⟨k, by omega⟩ := by simp [Fin.ext_iff]; omega
          have hne2 : (⟨i, hi⟩ : Fin m) ≠ ⟨k + 1, hk⟩ := by simp [Fin.ext_iff]; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          have hidx : (⟨i, by omega⟩ : Fin (k + 2 + r)) =
              Fin.castAdd r (Fin.castAdd 2 ⟨i, h1⟩) := by ext; simp
          rw [hidx, finAddCongr_castAdd, finAddCongr_castAdd]
          rfl
        · by_cases h2 : i = k
          · rcases h2 with rfl
            rw [Equiv.swap_apply_left]
            have hlt1 : i < i + 2 := by omega
            have h0 : (⟨i, hlt1⟩ : Fin (i + 2)) = Fin.natAdd i (0 : Fin 2) := by
              ext; simp
            have h1' : (⟨i, by omega⟩ : Fin (i + 2 + r)) =
                Fin.castAdd r (⟨i, hlt1⟩ : Fin (i + 2)) := by
              ext; simp
            rw [h1', finAddCongr_castAdd, h0, finAddCongr_natAdd]
            rfl
          · by_cases h3 : i = k + 1
            · rcases h3 with rfl
              rw [Equiv.swap_apply_right]
              have hlt1 : k + 1 < k + 2 := by omega
              have h0 : (⟨k + 1, hlt1⟩ : Fin (k + 2)) = Fin.natAdd k (1 : Fin 2) := by
                ext; simp
              have h1' : (⟨k + 1, by omega⟩ : Fin (k + 2 + r)) =
                  Fin.castAdd r (⟨k + 1, hlt1⟩ : Fin (k + 2)) := by ext; simp
              rw [h1', finAddCongr_castAdd, h0, finAddCongr_natAdd]
              rfl
            · have hne1 : (⟨i, hi⟩ : Fin m) ≠ ⟨k, by omega⟩ := by simp [Fin.ext_iff]; omega
              have hne2 : (⟨i, hi⟩ : Fin m) ≠ ⟨k + 1, hk⟩ := by simp [Fin.ext_iff]; omega
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              have hidx : (⟨i, by omega⟩ : Fin (k + 2 + r)) =
                  Fin.natAdd (k + 2) ⟨i - (k + 2), by omega⟩ := by ext; simp; omega
              rw [hidx, finAddCongr_natAdd]
              simp only [Fin.val_cast, Fin.val_natAdd]
              change k + (1 + 1) + (i - (k + 2)) = i
              omega
      rw [heq]; exact CliffordZXEq.refl _
    have hH_split :
        CliffordZXEq (hadamardLayer m)
          (comp (wire (finCongr hm_eq))
            (comp (tens (tens (hadamardLayer k) (hadamardLayer 2)) (hadamardLayer r))
              (wire (finCongr hm_eq).symm))) := by
      have hcast : ∀ m' (hm' : m' = m),
          CliffordZXEq (hadamardLayer m)
            (comp (wire (finCongr hm')) (comp (hadamardLayer m') (wire (finCongr hm').symm))) := by
        rintro m' rfl
        have hr : finCongr rfl = Equiv.refl (Fin m') := by ext i; rfl
        rw [hr]
        exact CliffordZXEq.symm
          (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _))
      have hlayer : CliffordZXEq (hadamardLayer (k + 2 + r))
          (tens (tens (hadamardLayer k) (hadamardLayer 2)) (hadamardLayer r)) :=
        CliffordZXEq.trans (CliffordZXEq.hadamardLayer_add (k + 2) r)
          (CliffordZXEq.tens_cong (CliffordZXEq.hadamardLayer_add k 2) (CliffordZXEq.refl _))
      exact CliffordZXEq.trans (hcast (k + 2 + r) hm_eq)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.comp_cong hlayer (CliffordZXEq.refl _)))
    -- Conjugate `hmid` by `wire (finCongr hm_eq)`!
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hH_split (CliffordZXEq.symm hwire_eq)) ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.comp_cong hwire_eq (CliffordZXEq.symm hH_split))
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.comp_assoc _ _ _)
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.comp_assoc _ _ _)
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong (CliffordZXEq.wire_inv_left _) (CliffordZXEq.refl _)))) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.id_comp _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hmid (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.symm ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_inv_left _)
      (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.id_comp _
  -- Lift from adjacent transpositions to all transpositions, then all permutations!
  have hmul_comm : ∀ p q : Equiv.Perm (Fin m),
      CliffordZXEq (comp (hadamardLayer m) (wire p)) (comp (wire p) (hadamardLayer m)) →
      CliffordZXEq (comp (hadamardLayer m) (wire q)) (comp (wire q) (hadamardLayer m)) →
      CliffordZXEq (comp (hadamardLayer m) (wire (p.trans q)))
        (comp (wire (p.trans q)) (hadamardLayer m)) := by
    intro p q hp hq
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.wire_comp p q))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hq (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hp) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.wire_comp p q) (CliffordZXEq.refl _)
  have hswap_lt : ∀ (d : ℕ) (i j : Fin m), i.val + d = j.val →
      CliffordZXEq (comp (hadamardLayer m) (wire (Equiv.swap i j)))
        (comp (wire (Equiv.swap i j)) (hadamardLayer m)) := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      have h : i = j := Fin.ext (by omega)
      subst h
      rw [Equiv.swap_self]
      exact CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.symm (CliffordZXEq.id_comp _))
    | succ d ih =>
      intro i j hij
      cases d with
      | zero =>
        have hi : i = ⟨i.val, i.isLt⟩ := rfl
        have hj : j = ⟨i.val + 1, by omega⟩ := by ext; simp; omega
        rw [hi, hj]
        exact hadj i.val (by omega)
      | succ d' =>
        let k : Fin m := ⟨i.val + 1, by omega⟩
        have h1 := hadj i.val (by omega)
        have h2 := ih k j (by simp [k]; omega)
        have hconj : Equiv.swap i j =
            ((Equiv.swap i k).trans (Equiv.swap k j)).trans (Equiv.swap i k) := by
          ext x
          have hik : i ≠ k := by intro h; have := congrArg Fin.val h; simp [k] at this
          have hjk : j ≠ k := by intro h; have := congrArg Fin.val h; simp [k] at this; omega
          have hij' : i ≠ j := by intro h; have := congrArg Fin.val h; omega
          by_cases hxi : x = i
          · rcases hxi with rfl
            simp [Equiv.swap_apply_of_ne_of_ne hij'.symm hjk]
          · by_cases hxj : x = j
            · rcases hxj with rfl
              simp [Equiv.swap_apply_of_ne_of_ne hij'.symm hjk]
            · by_cases hxk : x = k
              · rcases hxk with rfl
                simp [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
                  Equiv.swap_apply_of_ne_of_ne hik hij']
              · simp [Equiv.swap_apply_of_ne_of_ne, hxi, hxj, hxk]
        rw [hconj]
        exact hmul_comm _ _ (hmul_comm _ _ h1 h2) h1
  have hswap : ∀ i j : Fin m,
      CliffordZXEq (comp (hadamardLayer m) (wire (Equiv.swap i j)))
        (comp (wire (Equiv.swap i j)) (hadamardLayer m)) := by
    intro i j
    rcases le_total i.val j.val with hle | hle
    · exact hswap_lt (j.val - i.val) i j (by omega)
    · rw [Equiv.swap_comm]
      exact hswap_lt (i.val - j.val) j i (by omega)
  induction e using Equiv.Perm.swap_induction_on with
  | one =>
    exact CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.symm (CliffordZXEq.id_comp _))
  | swap_mul f x y hxy ih =>
    have heq : Equiv.swap x y * f = f.trans (Equiv.swap x y) := rfl
    rw [heq]
    exact hmul_comm f (Equiv.swap x y) ih (hswap x y)

/-! ### 2. Colour-reversed `X`-spider rules and 1-wire fusion -/

/-- `xSpider 1 1 0 ≈ id 1`. -/
theorem CliffordZXEq.xSpider_id : CliffordZXEq (xSpider 1 1 0) (id 1) := by
  refine CliffordZXEq.trans (CliffordZXEq.color_change 1 1 0) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong CliffordZXEq.hadamardLayer_one
    (CliffordZXEq.comp_cong CliffordZXEq.zSpider_id CliffordZXEq.hadamardLayer_one)) ?_
  exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.id_comp _)) CliffordZXEq.hadamard_cancel

/-- `xSpider m n (α + 2π) ≈ xSpider m n α`. -/
theorem CliffordZXEq.xSpider_period (m n : ℕ) (α : ℝ) :
    CliffordZXEq (xSpider m n (α + 2 * π)) (xSpider m n α) :=
  CliffordZXEq.trans (CliffordZXEq.color_change m n (α + 2 * π))
    (CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.zSpider_period m n α) (CliffordZXEq.refl _)))
      (CliffordZXEq.symm (CliffordZXEq.color_change m n α)))

/-- Wire permutation symmetry for `X`-spiders. -/
theorem CliffordZXEq.xSpider_perm {m n : ℕ} (e₁ : Equiv.Perm (Fin m)) (e₂ : Equiv.Perm (Fin n))
    (α : ℝ) :
    CliffordZXEq (comp (wire e₂) (comp (xSpider m n α) (wire e₁))) (xSpider m n α) := by
  refine CliffordZXEq.trans
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.color_change m n α) (CliffordZXEq.refl _))) ?_
  refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.color_change m n α))
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.comp_assoc _ _ _)
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans
    (CliffordZXEq.comp_cong
      (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.hadamardLayer_wire e₂))
        (CliffordZXEq.refl _))
      (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  refine CliffordZXEq.trans
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.hadamardLayer_wire e₁)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  exact CliffordZXEq.comp_cong (CliffordZXEq.zSpider_perm e₁ e₂ α) (CliffordZXEq.refl _)

/-- Colour-reversed fusion for `X`-spiders. -/
theorem CliffordZXEq.xSpider_fuse (m₁ n₁ m₂ n₂ : ℕ) (α β : ℝ) :
    CliffordZXEq
      (comp (tens (id n₁) (xSpider (1 + m₂) n₂ β))
        (comp (wire (finCongr (Nat.add_assoc n₁ 1 m₂)))
          (tens (xSpider m₁ (n₁ + 1) α) (id m₂))))
      (xSpider (m₁ + m₂) (n₁ + n₂) (α + β)) := by
  refine CliffordZXEq.trans ?_
    (CliffordZXEq.symm (CliffordZXEq.color_change (m₁ + m₂) (n₁ + n₂) (α + β)))
  refine CliffordZXEq.trans ?_ (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.zSpider_fuse m₁ n₁ m₂ n₂ α β) (CliffordZXEq.refl _)))
  have hL : CliffordZXEq
      (tens (id n₁) (xSpider (1 + m₂) n₂ β))
      (comp (tens (hadamardLayer n₁) (hadamardLayer n₂))
        (comp (tens (id n₁) (zSpider (1 + m₂) n₂ β))
          (tens (hadamardLayer n₁) (tens (hadamardLayer 1) (hadamardLayer m₂))))) := by
    have hstep1 : CliffordZXEq (tens (id n₁) (xSpider (1 + m₂) n₂ β))
        (tens (comp (hadamardLayer n₁) (comp (id n₁) (hadamardLayer n₁)))
          (comp (hadamardLayer n₂) (comp (zSpider (1 + m₂) n₂ β) (hadamardLayer (1 + m₂))))) :=
      CliffordZXEq.tens_cong
        (CliffordZXEq.symm (CliffordZXEq.trans
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.id_comp _))
          (CliffordZXEq.hadamardLayer_cancel n₁)))
        (CliffordZXEq.color_change (1 + m₂) n₂ β)
    refine CliffordZXEq.trans hstep1 ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.hadamardLayer_add 1 m₂))
  have hR : CliffordZXEq
      (tens (xSpider m₁ (n₁ + 1) α) (id m₂))
      (comp (tens (tens (hadamardLayer n₁) (hadamardLayer 1)) (hadamardLayer m₂))
        (comp (tens (zSpider m₁ (n₁ + 1) α) (id m₂))
          (tens (hadamardLayer m₁) (hadamardLayer m₂)))) := by
    have hstep1 : CliffordZXEq (tens (xSpider m₁ (n₁ + 1) α) (id m₂))
        (tens (comp (hadamardLayer (n₁ + 1)) (comp (zSpider m₁ (n₁ + 1) α) (hadamardLayer m₁)))
          (comp (hadamardLayer m₂) (comp (id m₂) (hadamardLayer m₂)))) :=
      CliffordZXEq.tens_cong
        (CliffordZXEq.color_change m₁ (n₁ + 1) α)
        (CliffordZXEq.symm (CliffordZXEq.trans
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.id_comp _))
          (CliffordZXEq.hadamardLayer_cancel m₂)))
    refine CliffordZXEq.trans hstep1 ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)) ?_
    refine CliffordZXEq.comp_cong
      (CliffordZXEq.tens_cong (CliffordZXEq.hadamardLayer_add n₁ 1) (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)
  have hmid_cancel : CliffordZXEq
      (comp (tens (hadamardLayer n₁) (tens (hadamardLayer 1) (hadamardLayer m₂)))
        (comp (wire (finCongr (Nat.add_assoc n₁ 1 m₂)))
          (tens (tens (hadamardLayer n₁) (hadamardLayer 1)) (hadamardLayer m₂))))
      (wire (finCongr (Nat.add_assoc n₁ 1 m₂))) := by
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.tens_assoc (hadamardLayer n₁) (hadamardLayer 1) (hadamardLayer m₂))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.tens_comp _ _ _ _) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.tens_cong (CliffordZXEq.hadamardLayer_cancel n₁)
        (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (CliffordZXEq.hadamardLayer_cancel 1)
            (CliffordZXEq.hadamardLayer_cancel m₂)))) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong
        (CliffordZXEq.trans
          (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.id_tens_id 1 m₂))
          (CliffordZXEq.id_tens_id n₁ (1 + m₂)))
        (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.id_comp _
  refine CliffordZXEq.trans
    (CliffordZXEq.comp_cong hL (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hR)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.hadamardLayer_add n₁ n₂)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans ?_ (CliffordZXEq.comp_assoc _ _ _)
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hmid_cancel (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.hadamardLayer_add m₁ m₂))

/-- `xSpider 2 0 0 ≈ cap` and hence `xSpider 2 0 0 ≈ zSpider 2 0 0`. -/
theorem CliffordZXEq.xCap_eq_zCap : CliffordZXEq (xSpider 2 0 0) (zSpider 2 0 0) := by
  refine CliffordZXEq.trans (CliffordZXEq.color_change 2 0 0) ?_
  have hH2 : CliffordZXEq (hadamardLayer 2) (tens hadamard hadamard) :=
    CliffordZXEq.trans (CliffordZXEq.hadamardLayer_add 1 1)
      (CliffordZXEq.tens_cong CliffordZXEq.hadamardLayer_one CliffordZXEq.hadamardLayer_one)
  refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
  refine CliffordZXEq.trans
    (CliffordZXEq.comp_cong (CliffordZXEq.symm CliffordZXEq.cap_eq_zSpider) hH2) ?_
  exact CliffordZXEq.trans CliffordZXEq.hadamard_cap CliffordZXEq.cap_eq_zSpider

/-- `xSpider 0 2 0 ≈ cup` and hence `xSpider 0 2 0 ≈ zSpider 0 2 0`. -/
theorem CliffordZXEq.xCup_eq_zCup : CliffordZXEq (xSpider 0 2 0) (zSpider 0 2 0) := by
  refine CliffordZXEq.trans (CliffordZXEq.color_change 0 2 0) ?_
  have hH2 : CliffordZXEq (hadamardLayer 2) (tens hadamard hadamard) :=
    CliffordZXEq.trans (CliffordZXEq.hadamardLayer_add 1 1)
      (CliffordZXEq.tens_cong CliffordZXEq.hadamardLayer_one CliffordZXEq.hadamardLayer_one)
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hH2 (CliffordZXEq.comp_id _)) ?_
  refine CliffordZXEq.trans
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm CliffordZXEq.cup_eq_zSpider)) ?_
  exact CliffordZXEq.trans CliffordZXEq.hadamard_cup CliffordZXEq.cup_eq_zSpider

/-- Simple 1-wire `Z`-spider fusion: `zSpider 1 n β ∘ zSpider m 1 α ≈ zSpider m n (α + β)`. -/
theorem CliffordZXEq.zSpider_comp_zSpider (m n : ℕ) (α β : ℝ) :
    CliffordZXEq (comp (zSpider 1 n β) (zSpider m 1 α)) (zSpider m n (α + β)) := by
  have hf := CliffordZXEq.zSpider_fuse m 0 0 n α β
  -- Wrap `hf` on the output with `wire (finCongr (Nat.zero_add n))`
  have hout : ∀ k (hk : k = n),
      CliffordZXEq (comp (wire (finCongr hk)) (zSpider (m + 0) k (α + β)))
        (zSpider m n (α + β)) := by
    rintro k rfl
    have he : finCongr rfl = Equiv.refl (Fin k) := by ext i; rfl
    rw [he]
    exact CliffordZXEq.id_comp _
  have hL := CliffordZXEq.tens_zero_left (zSpider (1 + 0) n β)
  have hR : CliffordZXEq (tens (zSpider m (0 + 1) α) (id 0))
      (comp (wire (finCongr (Nat.add_zero (0 + 1))).symm) (zSpider m (0 + 1) α)) := by
    have h0 := CliffordZXEq.tens_zero_right (zSpider m (0 + 1) α)
    have he1 : finCongr (Nat.add_zero (0 + 1)) = Equiv.refl (Fin (0 + 1)) := by ext i; rfl
    have he2 : finCongr (Nat.add_zero m) = Equiv.refl (Fin m) := by ext i; rfl
    rw [he1, he2] at h0
    rw [he1]
    exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans h0 (CliffordZXEq.trans (CliffordZXEq.comp_id _)
        (CliffordZXEq.symm (CliffordZXEq.id_comp _))))
  have he_all : CliffordZXEq
      (comp (wire (finCongr (Nat.zero_add (1 + 0))))
        (comp (wire (finCongr (Nat.add_assoc 0 1 0)))
          (wire (finCongr (Nat.add_zero (0 + 1))).symm)))
      (id 1) := by
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_comp _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.wire_comp _ _) ?_
    have heq :
        (((finCongr (Nat.add_zero (0 + 1))).symm.trans (finCongr (Nat.add_assoc 0 1 0))).trans
          (finCongr (Nat.zero_add (1 + 0)))) = Equiv.refl (Fin 1) := by
      ext i; fin_cases i; rfl
    rw [heq]; exact CliffordZXEq.refl _
  refine CliffordZXEq.trans ?_ (hout (0 + n) (Nat.zero_add n))
  refine CliffordZXEq.trans ?_ (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hf)
  refine CliffordZXEq.symm ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hL (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  refine CliffordZXEq.trans
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hR)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong he_all (CliffordZXEq.refl _)) ?_
  exact CliffordZXEq.id_comp _

/-- Simple 1-wire `X`-spider fusion: `xSpider 1 n β ∘ xSpider m 1 α ≈ xSpider m n (α + β)`. -/
theorem CliffordZXEq.xSpider_comp_xSpider (m n : ℕ) (α β : ℝ) :
    CliffordZXEq (comp (xSpider 1 n β) (xSpider m 1 α)) (xSpider m n (α + β)) := by
  refine CliffordZXEq.trans
    (CliffordZXEq.comp_cong (CliffordZXEq.color_change 1 n β) (CliffordZXEq.color_change m 1 α)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.color_change m n (α + β)))
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  have hmid :
      CliffordZXEq
        (comp (comp (zSpider 1 n β) (hadamardLayer 1))
          (comp (hadamardLayer 1) (zSpider m 1 α)))
        (zSpider m n (α + β)) := by
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.hadamardLayer_cancel 1) (CliffordZXEq.refl _))) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.id_comp _)) ?_
    exact CliffordZXEq.zSpider_comp_zSpider m n α β
  refine CliffordZXEq.trans
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  exact CliffordZXEq.comp_cong hmid (CliffordZXEq.refl _)

/-! ### 3. The 6-line Hopf derivation from the 7 Clifford ZX rules -/

/-- **The Hopf Law** (`hopf`): `xSpider 2 1 0 ∘ zSpider 1 2 0 ≈ xSpider 0 1 0 ∘ zSpider 1 0 0`,
derived purely from the 7 Clifford ZX rules (spider fusion, colour change, copy, bialgebra,
identity, and H-cancellation). -/
theorem CliffordZXEq.hopf :
    CliffordZXEq (comp (xSpider 2 1 0) (zSpider 1 2 0)) (comp (xSpider 0 1 0) (zSpider 1 0 0)) := by
  let L : ZXDiagram 1 1 := comp (xSpider 2 1 0) (zSpider 1 2 0)
  -- Step 1: `X_1^0 ∘ L ≈ Z_1^0`
  have h1 : CliffordZXEq (comp (xSpider 1 0 0) L) (zSpider 1 0 0) := by
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (by simpa using CliffordZXEq.xSpider_comp_xSpider 2 0 0 0)
        (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong CliffordZXEq.xCap_eq_zCap (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.symm CliffordZXEq.cap_eq_zSpider)
        (CliffordZXEq.refl _)) ?_
    have hsl := CliffordZXEq.zSpider_selfLoop 1 0 0
    have h0 := CliffordZXEq.tens_zero_left cap
    have he0 : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have he2 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; rfl
    have he0' : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [he0, he2] at h0
    rw [he0'] at hsl
    refine CliffordZXEq.trans ?_ hsl
    refine CliffordZXEq.symm ?_
    refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
    refine CliffordZXEq.comp_cong ?_ (CliffordZXEq.refl _)
    exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans h0 (CliffordZXEq.comp_id _))
  -- Step 2: `wire (add_zero 1) ∘ (id 1 ⊗ X_1^0) ∘ Z_1^2 ≈ X_0^1 ∘ X_1^0`
  have h2 : CliffordZXEq
      (comp (wire (finCongr (Nat.add_zero 1))) (comp (tens (id 1) (xSpider 1 0 0)) (zSpider 1 2 0)))
      (comp (xSpider 0 1 0) (xSpider 1 0 0)) := by
    have hz12 : CliffordZXEq (zSpider 1 2 0)
        (comp (tens (id 1) (zSpider 2 1 0))
          (comp (wire (finCongr (Nat.add_assoc 1 1 1)))
            (tens (zSpider 0 2 0) (id 1)))) := by
      have h' : CliffordZXEq
          (comp (tens (id 1) (zSpider (1 + 1) 1 0))
            (comp (wire (finCongr (Nat.add_assoc 1 1 1)))
              (tens (zSpider 0 (1 + 1) 0) (id 1))))
          (zSpider (0 + 1) (1 + 1) (0 + 0)) := CliffordZXEq.zSpider_fuse 0 1 1 1 0 0
      simpa using CliffordZXEq.symm h'
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hz12)) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong
            (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
              (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.copy_effect 2 0)))
            (CliffordZXEq.refl _)))) ?_
    have hxef2 : CliffordZXEq (xEffectLayer 2 0)
        (comp (wire (finCongr (Nat.add_zero 0))) (tens (xSpider 1 0 0) (xSpider 1 0 0))) := by
      change CliffordZXEq
        (comp (wire (finCongr (Nat.add_zero 0)))
          (tens (comp (wire (finCongr (Nat.add_zero 0))) (tens (id 0) (xSpider 1 0 0)))
            (xSpider 1 0 0))) _
      have h1' : CliffordZXEq
          (comp (wire (finCongr (Nat.add_zero 0))) (tens (id 0) (xSpider 1 0 0)))
          (xSpider 1 0 0) := by
        have h0 := CliffordZXEq.tens_zero_left (xSpider 1 0 0)
        have ha : finCongr (Nat.zero_add 0) = finCongr (Nat.add_zero 0) := by ext i; exact i.elim0
        have hb : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
        rw [ha, hb] at h0
        exact CliffordZXEq.trans h0 (CliffordZXEq.comp_id _)
      exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.tens_cong h1' (CliffordZXEq.refl _))
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong (CliffordZXEq.refl _) hxef2)
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.tens_cong (CliffordZXEq.symm CliffordZXEq.xCup_eq_zCup)
              (CliffordZXEq.refl _))))) ?_
    have hw0 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [hw0]
    have ht_id0 : CliffordZXEq
        (tens (id 1) (comp (id 0) (tens (xSpider 1 0 0) (xSpider 1 0 0))))
        (tens (id 1) (tens (xSpider 1 0 0) (xSpider 1 0 0))) :=
      CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.id_comp _)
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong ht_id0 (CliffordZXEq.refl _))) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong
            (CliffordZXEq.symm (CliffordZXEq.tens_assoc (id 1) (xSpider 1 0 0) (xSpider 1 0 0)))
            (CliffordZXEq.refl _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.comp_assoc _ _ _) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong
        (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _) (CliffordZXEq.refl _))
        (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_id _)))) ?_
    have hx_eat : CliffordZXEq (comp (tens (id 1) (xSpider 1 0 0)) (xSpider 0 2 0))
        (comp (wire (finCongr (Nat.add_zero 1)).symm) (xSpider 0 1 0)) := by
      have hfx : CliffordZXEq
          (comp (tens (id 1) (xSpider 1 0 0))
            (comp (wire (finCongr (Nat.add_assoc 1 1 0))) (tens (xSpider 0 2 0) (id 0))))
          (xSpider 0 1 0) := by
        simpa using CliffordZXEq.xSpider_fuse 0 1 0 0 0 0
      have h0 : CliffordZXEq (tens (xSpider 0 2 0) (id 0))
          (comp (wire (finCongr (Nat.add_zero 2)).symm) (xSpider 0 2 0)) := by
        have htz := CliffordZXEq.tens_zero_right (xSpider 0 2 0)
        have ha : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
        have hb : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
        rw [ha, hb] at htz
        exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans htz (CliffordZXEq.trans (CliffordZXEq.comp_id _)
            (CliffordZXEq.symm (CliffordZXEq.id_comp _))))
      have he1 : finCongr (Nat.add_assoc 1 1 0) = Equiv.refl (Fin 2) := by ext i; rfl
      have he2 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
      have he3 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
      rw [he1] at hfx
      rw [he3] at h0
      rw [he2]
      refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      refine CliffordZXEq.trans ?_ hfx
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.symm ?_
      exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.trans h0 (CliffordZXEq.id_comp _))
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.tens_cong hx_eat (CliffordZXEq.refl _))) ?_
    have he_w : ((finCongr (Nat.add_assoc 1 0 0)).trans (finCongr (Nat.add_zero 1))) =
        finCongr (Nat.add_zero (1 + 0)) := by ext i; fin_cases i; rfl
    rw [he_w]
    have hsep : CliffordZXEq
        (tens (comp (wire (finCongr (Nat.add_zero 1)).symm) (xSpider 0 1 0)) (xSpider 1 0 0))
        (comp (tens (xSpider 0 1 0) (id 0)) (tens (id 0) (xSpider 1 0 0))) := by
      have he1 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
      rw [he1]
      refine CliffordZXEq.trans
        (CliffordZXEq.tens_cong (CliffordZXEq.trans (CliffordZXEq.id_comp _)
          (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
          (CliffordZXEq.symm (CliffordZXEq.id_comp _))) ?_
      exact CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hsep) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    have htop := CliffordZXEq.tens_zero_right (xSpider 0 1 0)
    have hbot := CliffordZXEq.tens_zero_left (xSpider 1 0 0)
    have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have h00' : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have h01' : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; rfl
    have h10' : finCongr (Nat.add_zero (1 + 0)) = finCongr (Nat.add_zero 1) := by
      ext i; fin_cases i; rfl
    rw [h10']
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    rw [h00]
    rw [h00', h01'] at hbot
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans hbot (CliffordZXEq.comp_id _))
  -- Step 3: `Z_1^2 ∘ L ≈ (L ⊗ L) ∘ Z_1^2`
  have h3 : CliffordZXEq (comp (zSpider 1 2 0) L) (comp (tens L L) (zSpider 1 2 0)) := by
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.comp_cong CliffordZXEq.bialgebra (CliffordZXEq.refl _)) ?_
    have hz14 : CliffordZXEq (comp (tens (zSpider 1 2 0) (zSpider 1 2 0)) (zSpider 1 2 0))
        (zSpider 1 4 0) := by
      have hstep1 : CliffordZXEq (comp (tens (id 1) (zSpider 1 2 0)) (zSpider 1 2 0))
          (zSpider 1 3 0) := by
        have hf := CliffordZXEq.zSpider_fuse 1 1 0 2 0 0
        have htz := CliffordZXEq.tens_zero_right (zSpider 1 2 0)
        have he1 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
        have he2 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
        have he3 : finCongr (Nat.add_assoc 1 1 0) = Equiv.refl (Fin 2) := by ext i; rfl
        rw [he1, he2] at htz
        rw [he3] at hf
        refine CliffordZXEq.trans ?_ (by simpa using hf)
        refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
        refine CliffordZXEq.symm ?_
        exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
            (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
      have hstep2 : CliffordZXEq (comp (tens (zSpider 1 2 0) (id 2)) (zSpider 1 3 0))
          (zSpider 1 4 0) := by
        have hf := CliffordZXEq.zSpider_fuse 1 2 0 2 0 0
        have htz := CliffordZXEq.tens_zero_right (zSpider 1 3 0)
        have he1 : finCongr (Nat.add_zero 3) = Equiv.refl (Fin 3) := by ext i; rfl
        have he2 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
        have he3 : finCongr (Nat.add_assoc 2 1 0) = Equiv.refl (Fin 3) := by ext i; rfl
        rw [he1, he2] at htz
        rw [he3] at hf
        have hsw := CliffordZXEq.tens_swap (zSpider 1 2 0) (id 2)
        have hperm_out := CliffordZXEq.zSpider_perm (Equiv.refl (Fin 1)) (blockSwap 2 2) (0 : ℝ)
        have hperm_in := CliffordZXEq.zSpider_perm (Equiv.refl (Fin 1)) (blockSwap 1 2) (0 : ℝ)
        have h13 : CliffordZXEq (comp (wire (blockSwap 1 2)) (zSpider 1 3 0)) (zSpider 1 3 0) :=
          CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.comp_id _))) hperm_in
        have hinv_bs : CliffordZXEq (comp (wire (blockSwap 2 2)) (wire (blockSwap 2 2))) (id 4)
          := by
          refine CliffordZXEq.trans (CliffordZXEq.wire_comp _ _) ?_
          have heq : (blockSwap 2 2).trans (blockSwap 2 2) = Equiv.refl (Fin 4) := by
            ext i; fin_cases i <;> rfl
          rw [heq]; exact CliffordZXEq.refl _
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
        refine CliffordZXEq.trans
          (CliffordZXEq.comp_cong (CliffordZXEq.symm hinv_bs) (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
            (CliffordZXEq.comp_cong hsw (CliffordZXEq.refl _)))) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
            (CliffordZXEq.comp_cong (CliffordZXEq.refl _) h13))) ?_
        have hfuse2 : CliffordZXEq (comp (tens (id 2) (zSpider 1 2 0)) (zSpider 1 3 0))
            (zSpider 1 4 0) := by
          refine CliffordZXEq.trans ?_ (by simpa using hf)
          refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
          refine CliffordZXEq.symm ?_
          exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
            (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hfuse2) ?_
        exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.comp_id _))) hperm_out
      have hsplit : CliffordZXEq (tens (zSpider 1 2 0) (zSpider 1 2 0))
          (comp (tens (zSpider 1 2 0) (id 2)) (tens (id 1) (zSpider 1 2 0))) := by
        refine CliffordZXEq.symm ?_
        exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _))
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong hsplit (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hstep1) hstep2
    have hperm_z14 : CliffordZXEq
        (comp (wire bialgPerm) (comp (tens (zSpider 1 2 0) (zSpider 1 2 0)) (zSpider 1 2 0)))
        (comp (tens (zSpider 1 2 0) (zSpider 1 2 0)) (zSpider 1 2 0)) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hz14) ?_
      refine CliffordZXEq.trans ?_ (CliffordZXEq.symm hz14)
      exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
        (CliffordZXEq.zSpider_perm (Equiv.refl (Fin 1)) bialgPerm 0)
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) hperm_z14)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.tens_comp _ _ _ _) (CliffordZXEq.refl _)
  -- Step 4: Compose both sides of `h3` on the left with `wire (add_zero 1) ∘ (id 1 ⊗ X_1^0)`
  have h4_lhs : CliffordZXEq
      (comp (wire (finCongr (Nat.add_zero 1)))
        (comp (tens (id 1) (xSpider 1 0 0)) (comp (zSpider 1 2 0) L)))
      (comp (xSpider 0 1 0) (zSpider 1 0 0)) := by
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong h2 (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) h1
  have h4_rhs : CliffordZXEq
      (comp (wire (finCongr (Nat.add_zero 1)))
        (comp (tens (id 1) (xSpider 1 0 0)) (comp (tens L L) (zSpider 1 2 0))))
      L := by
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.comp_cong
          (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
            (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) h1))
          (CliffordZXEq.refl _)))) ?_
    have hsplit : CliffordZXEq (tens L (zSpider 1 0 0))
        (comp (tens L (id 0)) (tens (id 1) (zSpider 1 0 0))) := by
      refine CliffordZXEq.symm ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _))
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong hsplit (CliffordZXEq.refl _))
        (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.tens_zero_right L)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    have hz_eat : CliffordZXEq
        (comp (wire (finCongr (Nat.add_zero 1)))
          (comp (tens (id 1) (zSpider 1 0 0)) (zSpider 1 2 0)))
        (id 1) := by
      have hf := CliffordZXEq.zSpider_fuse 1 1 0 0 0 0
      have htz := CliffordZXEq.tens_zero_right (zSpider 1 2 0)
      have he1 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
      have he2 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
      have he3 : finCongr (Nat.add_assoc 1 1 0) = Equiv.refl (Fin 2) := by ext i; rfl
      rw [he1, he2] at htz
      rw [he3] at hf
      rw [he2]
      refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
      refine CliffordZXEq.trans ?_ CliffordZXEq.zSpider_id
      refine CliffordZXEq.trans ?_ (by simpa using hf)
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.symm ?_
      exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hz_eat)
      (CliffordZXEq.comp_id _)
  exact CliffordZXEq.trans (CliffordZXEq.symm h4_rhs)
    (CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm h3)))
      h4_lhs)

end ZXDiagram

end Papers.arxiv_2404_07828
