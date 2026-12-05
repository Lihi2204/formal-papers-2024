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

public import Papers.arxiv_2404_07828.ScalableWire

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Scalable ZX Layer Laws and Bold Spiders (`zCopy`, `xAdd`, `zMerge`)

This module builds the scalable bold spiders and register-layer identities of Section 1.2
(`sec:scalable-zx`) of Kissinger and van de Wetering (`arXiv:2404.07828`):

* **Layer splitting & permutation invariance**: `zEffectLayer_add`, `zStateLayer_add`,
  `xStateLayer_add`, and `zEffectLayer_wire`.
* **Scalable bold spiders**: `zCopy n`, `xAdd n`, and `zMerge n`, with exact linear-map semantics
  `sem_zCopy_apply` and scalable laws `zCopy_comm`, `zCopy_delete_right`, `zCopy_delete_left`,
  `zCopy_assoc`, `zCopy_add`, scalable bialgebra `zCopy_xAdd`, and `zMerge_zStateLayer`.
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real

namespace ZXDiagram

/-! ### 1. Layer splitting and wire-permutation invariance -/

/-- `zEffectLayer (a + b) α ≈ wire (add_zero 0) ∘ (zEffectLayer a α ⊗ zEffectLayer b α)`. -/
theorem CliffordZXEq.zEffectLayer_add (a b : ℕ) (α : ℝ) :
    CliffordZXEq (zEffectLayer (a + b) α)
      (comp (wire (finCongr (Nat.add_zero 0)))
        (tens (zEffectLayer a α) (zEffectLayer b α))) := by
  induction b with
  | zero =>
    have he0 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have hea : finCongr (Nat.add_zero a) = Equiv.refl (Fin a) := by ext i; rfl
    have htz := CliffordZXEq.tens_zero_right (zEffectLayer a α)
    rw [he0, hea] at htz; rw [he0]
    exact CliffordZXEq.symm (CliffordZXEq.trans htz (CliffordZXEq.comp_id _))
  | succ b ih =>
    have he0 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have he_ass : finCongr (Nat.add_assoc a b 1) = Equiv.refl (Fin (a + b + 1)) := by ext i; rfl
    have he0_ass : finCongr (Nat.add_assoc 0 0 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have hta := CliffordZXEq.tens_assoc (zEffectLayer a α) (zEffectLayer b α) (zSpider 1 0 α)
    rw [he0_ass, he_ass] at hta
    have hstep : CliffordZXEq
        (comp (wire (finCongr (Nat.add_zero 0))) (tens (zEffectLayer (a + b) α) (zSpider 1 0 α)))
        (comp (wire (finCongr (Nat.add_zero 0)))
          (tens (m₁ := a) (m₂ := b + 1) (zEffectLayer a α)
            (comp (wire (finCongr (Nat.add_zero 0)))
              (tens (zEffectLayer b α) (zSpider 1 0 α))))) := by
      rw [he0]
      refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
      refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      refine CliffordZXEq.trans (CliffordZXEq.tens_cong ih (CliffordZXEq.refl _)) ?_
      rw [he0]
      refine CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _)
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
      refine CliffordZXEq.trans hta ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_id _) ?_
      exact CliffordZXEq.tens_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.id_comp _))
    exact hstep

private theorem stateLayer_add (L : (n : ℕ) → ZXDiagram 0 n) (g : ZXDiagram 0 1)
    (h0 : L 0 = id 0)
    (hsucc : ∀ n, L (n + 1) = comp (tens (L n) g) (wire (finCongr (Nat.add_zero 0))))
    (a b : ℕ) :
    CliffordZXEq (L (a + b))
      (comp (tens (L a) (L b)) (wire (finCongr (Nat.add_zero 0)))) := by
  induction b with
  | zero =>
    have he0 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have hea : finCongr (Nat.add_zero a) = Equiv.refl (Fin a) := by ext i; rfl
    have htz := CliffordZXEq.tens_zero_right (L a)
    rw [he0, hea] at htz; rw [h0, he0]
    exact CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.comp_id _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz (CliffordZXEq.comp_id _))))
  | succ b ih =>
    have he0 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have he_ass : finCongr (Nat.add_assoc a b 1) = Equiv.refl (Fin (a + b + 1)) := by ext i; rfl
    have he0_ass : finCongr (Nat.add_assoc 0 0 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have hta := CliffordZXEq.tens_assoc (L a) (L b) g
    rw [he0_ass, he_ass] at hta
    change CliffordZXEq (L ((a + b) + 1)) _
    rw [hsucc (a + b), hsucc b, he0]
    refine CliffordZXEq.trans (CliffordZXEq.comp_id _) ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.comp_id _))
    refine CliffordZXEq.trans (CliffordZXEq.tens_cong ih (CliffordZXEq.refl _)) ?_
    rw [he0]
    refine CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
    refine CliffordZXEq.trans hta ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_id _) ?_
    exact CliffordZXEq.tens_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.comp_id _))

/-- `zStateLayer (a + b) α ≈ (zStateLayer a α ⊗ zStateLayer b α) ∘ wire (add_zero 0)`. -/
theorem CliffordZXEq.zStateLayer_add (a b : ℕ) (α : ℝ) :
    CliffordZXEq (zStateLayer (a + b) α)
      (comp (tens (zStateLayer a α) (zStateLayer b α))
        (wire (finCongr (Nat.add_zero 0)))) :=
  stateLayer_add (fun n ↦ zStateLayer n α) (zSpider 0 1 α) rfl (fun _ ↦ rfl) a b

/-- `xStateLayer (a + b) α ≈ (xStateLayer a α ⊗ xStateLayer b α) ∘ wire (add_zero 0)`. -/
theorem CliffordZXEq.xStateLayer_add (a b : ℕ) (α : ℝ) :
    CliffordZXEq (xStateLayer (a + b) α)
      (comp (tens (xStateLayer a α) (xStateLayer b α))
        (wire (finCongr (Nat.add_zero 0)))) :=
  stateLayer_add (fun n ↦ xStateLayer n α) (xSpider 0 1 α) rfl (fun _ ↦ rfl) a b

/-- Wire-permutation invariance of `zEffectLayer n α` for arbitrary `α : ℝ`. -/
theorem CliffordZXEq.zEffectLayer_wire {m n : ℕ} (e : Fin m ≃ Fin n) (α : ℝ) :
    CliffordZXEq (comp (zEffectLayer n α) (wire e)) (zEffectLayer m α) := by
  have hm : m = n := by simpa using Fintype.card_congr e
  subst hm
  have h1 : CliffordZXEq (zEffectLayer 1 α) (zSpider 1 0 α) := by
    have h0 := CliffordZXEq.tens_zero_left (zSpider 1 0 α)
    have ha : finCongr (Nat.zero_add 0) = finCongr (Nat.add_zero 0) := by ext i; exact i.elim0
    have hb : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
    rw [ha, hb] at h0
    exact CliffordZXEq.trans h0 (CliffordZXEq.comp_id _)
  have hswap2 : CliffordZXEq (comp (zEffectLayer 2 α) (wire (blockSwap 1 1)))
      (zEffectLayer 2 α) := by
    have h2 : CliffordZXEq (zEffectLayer 2 α)
        (comp (wire (finCongr (Nat.add_zero 0))) (tens (zSpider 1 0 α) (zSpider 1 0 α))) :=
      CliffordZXEq.trans (CliffordZXEq.zEffectLayer_add 1 1 α)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.tens_cong h1 h1))
    have hsw := CliffordZXEq.tens_swap (zSpider 1 0 α) (zSpider 1 0 α)
    have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have hbs0 : blockSwap 0 0 = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [hbs0] at hsw
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong h2 (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm h2)
    rw [h00]
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    exact CliffordZXEq.trans (CliffordZXEq.symm hsw) (CliffordZXEq.id_comp _)
  have hadj : ∀ (k : ℕ) (hk : k + 1 < m),
      CliffordZXEq (comp (zEffectLayer m α) (wire (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)))
        (zEffectLayer m α) := by
    intro k hk
    have hm_eq : k + 2 + (m - (k + 2)) = m := by omega
    let r : ℕ := m - (k + 2)
    have hsplit : ∀ m' (hm' : m' = m),
        CliffordZXEq (zEffectLayer m α) (comp (zEffectLayer m' α) (wire (finCongr hm').symm)) := by
      rintro m' rfl
      have hr : finCongr rfl = Equiv.refl (Fin m') := by ext i; rfl
      rw [hr]; exact CliffordZXEq.symm (CliffordZXEq.comp_id _)
    have hlayer : CliffordZXEq (zEffectLayer (k + 2 + r) α)
        (tens (tens (zEffectLayer k α) (zEffectLayer 2 α)) (zEffectLayer r α)) := by
      have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      refine CliffordZXEq.trans (CliffordZXEq.zEffectLayer_add (k + 2) r α) ?_
      rw [h00]
      refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
      refine CliffordZXEq.tens_cong (CliffordZXEq.trans (CliffordZXEq.zEffectLayer_add k 2 α) ?_)
        (CliffordZXEq.refl _)
      rw [h00]; exact CliffordZXEq.id_comp _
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
      refine CliffordZXEq.wire_congr ?_
      apply Equiv.ext
      intro i
      apply Fin.ext
      simp only [Equiv.trans_apply, finCongr_apply, finCongr_symm, Fin.val_cast, finAddCongr_val,
        Equiv.refl_apply, Equiv.swap_apply_def]
      by_cases h1 : i = ⟨k, by omega⟩
      · subst h1
        have hk1 : ¬ k < k := Nat.lt_irrefl k
        have hk2 : k < k + 2 := by omega
        simp only [hk2, hk1, ↓reduceDIte, ↓reduceIte, Nat.sub_self]
        rw [blockSwap_val 1 1]
        simp
      · by_cases h2 : i = ⟨k + 1, hk⟩
        · subst h2
          have hk1 : ¬ k + 1 < k := by omega
          have hk2 : k + 1 < k + 2 := by omega
          simp only [h1, hk2, hk1, ↓reduceDIte, ↓reduceIte]
          rw [blockSwap_val 1 1]
          dsimp only
          split_ifs <;> omega
        · have hi_ne1 : i.val ≠ k := fun h ↦ h1 (Fin.ext h)
          have hi_ne2 : i.val ≠ k + 1 := fun h ↦ h2 (Fin.ext h)
          simp only [h1, h2, ↓reduceIte]
          split_ifs
          · omega
          · rw [blockSwap_val 1 1]; split_ifs <;> omega
          · omega
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (hsplit (k + 2 + r) hm_eq)
      (CliffordZXEq.symm hwire_eq)) ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (hsplit (k + 2 + r) hm_eq))
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_inv_left _)
          (CliffordZXEq.refl _)) (CliffordZXEq.id_comp _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.comp_cong ?_ (CliffordZXEq.refl _)
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hlayer (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm hlayer)
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    refine CliffordZXEq.tens_cong ?_ (CliffordZXEq.comp_id _)
    exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) hswap2)
  have hmul : ∀ p q : Equiv.Perm (Fin m),
      CliffordZXEq (comp (zEffectLayer m α) (wire p)) (zEffectLayer m α) →
      CliffordZXEq (comp (zEffectLayer m α) (wire q)) (zEffectLayer m α) →
      CliffordZXEq (comp (zEffectLayer m α) (wire (p.trans q))) (zEffectLayer m α) := by
    intro p q hp hq
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.wire_comp p q)))
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong hq (CliffordZXEq.refl _)) hp))
  have hswap_lt : ∀ (d : ℕ) (i j : Fin m), i.val + d = j.val →
      CliffordZXEq (comp (zEffectLayer m α) (wire (Equiv.swap i j))) (zEffectLayer m α) := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      have h : i = j := Fin.ext (by omega)
      subst h; rw [Equiv.swap_self]; exact CliffordZXEq.comp_id _
    | succ d ih =>
      intro i j hij
      cases d with
      | zero =>
        have hi : i = ⟨i.val, i.isLt⟩ := rfl
        have hj : j = ⟨i.val + 1, by omega⟩ := by ext; simp; omega
        rw [hi, hj]; exact hadj i.val (by omega)
      | succ d' =>
        let k : Fin m := ⟨i.val + 1, by omega⟩
        have h1' := hadj i.val (by omega)
        have h2' := ih k j (by simp [k]; omega)
        have hconj : Equiv.swap i j =
            ((Equiv.swap i k).trans (Equiv.swap k j)).trans (Equiv.swap i k) := by
          ext x
          have hik : i ≠ k := by intro h; have := congrArg Fin.val h; simp [k] at this
          have hjk : j ≠ k := by intro h; have := congrArg Fin.val h; simp [k] at this; omega
          have hij' : i ≠ j := by intro h; have := congrArg Fin.val h; omega
          by_cases hxi : x = i
          · rcases hxi with rfl; simp [Equiv.swap_apply_of_ne_of_ne hij'.symm hjk]
          · by_cases hxj : x = j
            · rcases hxj with rfl; simp [Equiv.swap_apply_of_ne_of_ne hij'.symm hjk]
            · by_cases hxk : x = k
              · rcases hxk with rfl
                simp [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
                  Equiv.swap_apply_of_ne_of_ne hik hij']
              · simp [Equiv.swap_apply_of_ne_of_ne, hxi, hxj, hxk]
        rw [hconj]; exact hmul _ _ (hmul _ _ h1' h2') h1'
  have hswap : ∀ i j : Fin m,
      CliffordZXEq (comp (zEffectLayer m α) (wire (Equiv.swap i j))) (zEffectLayer m α) := by
    intro i j
    rcases le_total i.val j.val with hle | hle
    · exact hswap_lt (j.val - i.val) i j (by omega)
    · rw [Equiv.swap_comm]; exact hswap_lt (i.val - j.val) j i (by omega)
  induction e using Equiv.Perm.swap_induction_on with
  | one => exact CliffordZXEq.comp_id _
  | swap_mul f x y _ ih =>
    have heq : Equiv.swap x y * f = f.trans (Equiv.swap x y) := rfl
    rw [heq]; exact hmul f (Equiv.swap x y) ih (hswap x y)

/-! ### 2. Scalable bold spiders (`zCopy`, `xAdd`, `zMerge`) -/

/-- Bold `Z`-copy on an `n`-qubit register (`n → n + n`). -/
@[expose] def zCopy : (n : ℕ) → ZXDiagram n (n + n)
  | 0 => id 0
  | n + 1 => comp (wire (midSwap n n 1 1)) (tens (zCopy n) (zSpider 1 2 0))

/-- Bold `X`-addition on an `n`-qubit register (`n + n → n`). -/
@[expose] def xAdd : (n : ℕ) → ZXDiagram (n + n) n
  | 0 => id 0
  | n + 1 => comp (tens (xAdd n) (xSpider 2 1 0)) (wire (midSwap n 1 n 1))

/-- Bold `Z`-merge on an `n`-qubit register (`n + n → n`). -/
@[expose] def zMerge : (n : ℕ) → ZXDiagram (n + n) n
  | 0 => id 0
  | n + 1 => comp (tens (zMerge n) (zSpider 2 1 0)) (wire (midSwap n 1 n 1))

theorem zCopy_zero : zCopy 0 = id 0 := rfl
theorem zCopy_succ (n : ℕ) :
    zCopy (n + 1) = comp (wire (midSwap n n 1 1)) (tens (zCopy n) (zSpider 1 2 0)) := rfl
theorem zMerge_zero : zMerge 0 = id 0 := rfl
theorem zMerge_succ (n : ℕ) :
    zMerge (n + 1) = comp (tens (zMerge n) (zSpider 2 1 0)) (wire (midSwap n 1 n 1)) := rfl

private theorem midSwap_n_n_1_1_bitLeft {n : ℕ} (y : Fin ((n + 1) + (n + 1)) → Bool) :
    bitLeft (y ∘ midSwap n n 1 1) =
      bitAppend (fun i : Fin n ↦ bitLeft y i.castSucc)
        (fun i : Fin n ↦ bitRight y i.castSucc) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · simp only [bitLeft_apply, Function.comp_apply, bitAppend_castAdd]
    congr 1; ext
    rw [midSwap_val]
    simp only [Fin.val_castAdd, i.isLt, ↓reduceIte, Fin.val_castSucc]
  · simp only [bitLeft_apply, bitRight_apply, Function.comp_apply, bitAppend_natAdd]
    congr 1; ext
    rw [midSwap_val]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc]
    split_ifs <;> omega

private theorem midSwap_n_n_1_1_bitRight {n : ℕ} (y : Fin ((n + 1) + (n + 1)) → Bool) :
    bitRight (y ∘ midSwap n n 1 1) =
      bitAppend (fun _ : Fin 1 ↦ bitLeft y (Fin.last n))
        (fun _ : Fin 1 ↦ bitRight y (Fin.last n)) := by
  ext k
  have hk : k = Fin.castAdd 1 (0 : Fin 1) ∨ k = Fin.natAdd 1 (0 : Fin 1) := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hk with rfl | rfl
  · simp only [bitRight_apply, bitLeft_apply, Function.comp_apply, bitAppend_castAdd]
    congr 1; ext
    rw [midSwap_val]
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero, Fin.val_last]
    split_ifs <;> omega
  · simp only [bitRight_apply, Function.comp_apply, bitAppend_natAdd]
    congr 1; ext
    rw [midSwap_val]
    simp only [Fin.val_natAdd, Fin.val_zero, Fin.val_last]
    split_ifs <;> omega

theorem sem_zCopy_apply (n : ℕ) (y : Fin (n + n) → Bool) (x : Fin n → Bool) :
    (zCopy n).sem y x = if bitLeft y = x ∧ bitRight y = x then 1 else 0 := by
  induction n with
  | zero =>
    have hl : bitLeft y = x := funext fun i ↦ i.elim0
    have hr : bitRight y = x := funext fun i ↦ i.elim0
    have hyx : y = x := funext fun i ↦ i.elim0
    rw [hl, hr, hyx]; simp [zCopy, sem_id]
  | succ n ih =>
    rw [zCopy, sem_wire_comp, sem_tens_apply, ih, midSwap_n_n_1_1_bitLeft, midSwap_n_n_1_1_bitRight]
    simp only [bitLeft_bitAppend, bitRight_bitAppend, sem_zSpider_apply, Fin.forall_fin_one,
      Fin.isValue]
    have hb0 : bitAppend (fun _ : Fin 1 ↦ bitLeft y (Fin.last n))
        (fun _ : Fin 1 ↦ bitRight y (Fin.last n)) (0 : Fin 2) = bitLeft y (Fin.last n) := rfl
    have hb1 : bitAppend (fun _ : Fin 1 ↦ bitLeft y (Fin.last n))
        (fun _ : Fin 1 ↦ bitRight y (Fin.last n)) (1 : Fin 2) = bitRight y (Fin.last n) := rfl
    have hlast : (∀ j : Fin 2,
        bitAppend (fun _ : Fin 1 ↦ bitLeft y (Fin.last n))
          (fun _ : Fin 1 ↦ bitRight y (Fin.last n)) j = false) ↔
        bitLeft y (Fin.last n) = false ∧ bitRight y (Fin.last n) = false := by
      rw [Fin.forall_fin_two, hb0, hb1]
    have hlast_t : (∀ j : Fin 2,
        bitAppend (fun _ : Fin 1 ↦ bitLeft y (Fin.last n))
          (fun _ : Fin 1 ↦ bitRight y (Fin.last n)) j = true) ↔
        bitLeft y (Fin.last n) = true ∧ bitRight y (Fin.last n) = true := by
      rw [Fin.forall_fin_two, hb0, hb1]
    simp only [hlast, hlast_t, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have h1 : bitRight x 0 = x (Fin.last n) := rfl
    rw [h1]
    have hbit : (bitLeft y = x ∧ bitRight y = x) ↔
        ((fun i : Fin n ↦ bitLeft y i.castSucc) = bitLeft x ∧
         (fun i : Fin n ↦ bitRight y i.castSucc) = bitLeft x) ∧
        (bitLeft y (Fin.last n) = x (Fin.last n) ∧ bitRight y (Fin.last n) = x (Fin.last n)) := by
      constructor
      · rintro ⟨hl, hr⟩
        exact ⟨⟨funext fun i ↦ congrFun hl i.castSucc, funext fun i ↦ congrFun hr i.castSucc⟩,
          congrFun hl (Fin.last n), congrFun hr (Fin.last n)⟩
      · rintro ⟨⟨hl1, hr1⟩, hl2, hr2⟩
        refine ⟨funext fun k ↦ Fin.lastCases hl2 (fun i ↦ congrFun hl1 i) k,
          funext fun k ↦ Fin.lastCases hr2 (fun i ↦ congrFun hr1 i) k⟩
    rw [if_congr hbit rfl rfl]
    cases x (Fin.last n) <;> cases bitLeft y (Fin.last n) <;> cases bitRight y (Fin.last n) <;>
      by_cases hpre : (fun i : Fin n ↦ bitLeft y i.castSucc) = bitLeft x ∧
        (fun i : Fin n ↦ bitRight y i.castSucc) = bitLeft x <;>
      simp [hpre]

theorem CliffordZXEq.zCopy_comm (n : ℕ) :
    CliffordZXEq (comp (wire (blockSwap n n)) (zCopy n)) (zCopy n) := by
  induction n with
  | zero =>
    have h0 : blockSwap 0 0 = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [h0]; exact CliffordZXEq.id_comp _
  | succ n ih =>
    have heq : (midSwap n n 1 1).trans (blockSwap (n + 1) (n + 1)) =
        (finAddCongr (blockSwap n n) (blockSwap 1 1)).trans (midSwap n n 1 1) := by
      ext k
      simp only [Equiv.trans_apply, midSwap_val, blockSwap_val, finAddCongr_val]
      split_ifs <;> omega
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.wire_comp_eq heq)
        (CliffordZXEq.symm (CliffordZXEq.wire_comp _ _))) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong ih CliffordZXEq.zSpider_copy_comm)

theorem CliffordZXEq.zCopy_delete_right (n : ℕ) :
    CliffordZXEq
      (comp (wire (finCongr (Nat.add_zero n)))
        (comp (tens (id n) (zEffectLayer n 0)) (zCopy n)))
      (id n) := by
  induction n with
  | zero =>
    have h0 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [h0]
    exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.id_tens_id 0 0))
  | succ n ih =>
    have h0 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have hlayer : CliffordZXEq (tens (id (n + 1)) (zEffectLayer (n + 1) 0))
        (comp (wire (midSwap n 0 1 0))
          (comp (tens (tens (id n) (zEffectLayer n 0)) (tens (id 1) (zSpider 1 0 0)))
            (wire (midSwap n 1 n 1)))) := by
      have hid := CliffordZXEq.symm (CliffordZXEq.id_tens_id n 1)
      have hz : CliffordZXEq (zEffectLayer (n + 1) 0)
          (tens (zEffectLayer n 0) (zSpider 1 0 0)) := by
        change CliffordZXEq (comp (wire (finCongr (Nat.add_zero 0))) _) _
        rw [h0]; exact CliffordZXEq.id_comp _
      refine CliffordZXEq.trans (CliffordZXEq.tens_cong hid hz) ?_
      have hnat := CliffordZXEq.midSwap_natural (id n) (zEffectLayer n 0) (id 1) (zSpider 1 0 0)
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.wire_inv_right (midSwap n n 1 1)))) ?_
      rw [midSwap_symm]
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hnat)
        (CliffordZXEq.refl _)) (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
    have hinv_m : CliffordZXEq (comp (wire (midSwap n 1 n 1)) (wire (midSwap n n 1 1)))
        (id ((n + n) + 2)) := by
      rw [← midSwap_symm]; exact CliffordZXEq.wire_inv_left _
    have hw_out : (midSwap n 0 1 0).trans (finCongr (Nat.add_zero (n + 1))) =
        finAddCongr (finCongr (Nat.add_zero n)) (finCongr (Nat.add_zero 1)) := by
      ext k
      simp only [Equiv.trans_apply, midSwap_val, finAddCongr_val, finCongr_apply, Fin.val_cast]
      split_ifs <;> omega
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong hlayer (CliffordZXEq.refl _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp_eq hw_out) (CliffordZXEq.refl _)))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
            (CliffordZXEq.trans (CliffordZXEq.comp_cong hinv_m (CliffordZXEq.refl _))
              (CliffordZXEq.id_comp _)))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.tens_comp _ _ _ _)) ?_
    exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.trans (CliffordZXEq.tens_cong ih CliffordZXEq.zSpider_delete_right)
        (CliffordZXEq.id_tens_id n 1))

theorem CliffordZXEq.zCopy_delete_left (n : ℕ) :
    CliffordZXEq
      (comp (wire (finCongr (Nat.zero_add n)))
        (comp (tens (zEffectLayer n 0) (id n)) (zCopy n)))
      (id n) := by
  have hsw := CliffordZXEq.tens_swap (id n) (zEffectLayer n 0)
  have heq : (blockSwap n 0).trans (finCongr (Nat.zero_add n)) = finCongr (Nat.add_zero n) := by
    ext k; simp only [Equiv.trans_apply, blockSwap_val, finCongr_apply, Fin.val_cast]
    split_ifs <;> omega
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.zCopy_comm n)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.symm hsw) (CliffordZXEq.refl _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.comp_assoc _ _ _)
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp_eq heq) (CliffordZXEq.refl _))
    (CliffordZXEq.refl _)) ?_
  exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
    (CliffordZXEq.zCopy_delete_right n)

theorem CliffordZXEq.zCopy_assoc (n : ℕ) :
    CliffordZXEq
      (comp (wire (finCongr (Nat.add_assoc n n n)))
        (comp (tens (zCopy n) (id n)) (zCopy n)))
      (comp (tens (id n) (zCopy n)) (zCopy n)) := by
  induction n with
  | zero =>
    have h0 : finCongr (Nat.add_assoc 0 0 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [h0]
    exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
  | succ n ih =>
    let eL : Fin ((n + n + n) + (1 + 1 + 1)) ≃ Fin ((n + 1) + ((n + 1) + (n + 1))) :=
      (finAddCongr (finCongr (Nat.add_assoc n n n)) (finCongr (Nat.add_assoc 1 1 1))).trans
        ((midSwap n (n + n) 1 (1 + 1)).trans
          (finAddCongr (Equiv.refl (Fin (n + 1))) (midSwap n n 1 1)))
    have hL : CliffordZXEq
        (comp (wire (finCongr (Nat.add_assoc (n + 1) (n + 1) (n + 1))))
          (comp (tens (zCopy (n + 1)) (id (n + 1))) (zCopy (n + 1))))
        (comp (wire eL)
          (tens (comp (tens (zCopy n) (id n)) (zCopy n))
            (comp (tens (zSpider 1 2 0) (id 1)) (zSpider 1 2 0)))) := by
      have hid := CliffordZXEq.symm (CliffordZXEq.id_tens_id n 1)
      have htop : CliffordZXEq (tens (zCopy (n + 1)) (id (n + 1)))
          (comp (tens (wire (midSwap n n 1 1)) (id (n + 1)))
            (comp (wire (midSwap (n + n) n 2 1))
              (comp (tens (tens (zCopy n) (id n)) (tens (zSpider 1 2 0) (id 1)))
                (wire (midSwap n 1 n 1))))) := by
        refine CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.id_comp _))) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)) ?_
        refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
        refine CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl _) hid) ?_
        have hnat := CliffordZXEq.midSwap_natural (zCopy n) (id n) (zSpider 1 2 0) (id 1)
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.wire_inv_right (midSwap n n 1 1)))) ?_
        rw [midSwap_symm]
        refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
        exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hnat)
          (CliffordZXEq.refl _)) (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
      have hinv : CliffordZXEq (comp (wire (midSwap n 1 n 1)) (wire (midSwap n n 1 1)))
          (id ((n + n) + 2)) := by
        rw [← midSwap_symm]; exact CliffordZXEq.wire_inv_left _
      have hw : (midSwap (n + n) n 2 1).trans
          ((finAddCongr (midSwap n n 1 1) (Equiv.refl (Fin (n + 1)))).trans
            (finCongr (Nat.add_assoc (n + 1) (n + 1) (n + 1)))) = eL := by
        apply Equiv.ext; intro k; apply Fin.ext
        simp only [eL, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
        set x1 := midSwap (n + n) n 2 1 k
        have hx1 := midSwap_val (n + n) n 2 1 k
        have hx2 := finAddCongr_val (midSwap n n 1 1) (Equiv.refl (Fin (n + 1))) x1
        set y1 := finAddCongr (finCongr (Nat.add_assoc n n n)) (finCongr (Nat.add_assoc 1 1 1)) k
        have hy1 := finAddCongr_val (finCongr (Nat.add_assoc n n n))
          (finCongr (Nat.add_assoc 1 1 1)) k
        set y2 := midSwap n (n + n) 1 (1 + 1) y1
        have hy2 := midSwap_val n (n + n) 1 (1 + 1) y1
        have hy3 := finAddCongr_val (Equiv.refl (Fin (n + 1))) (midSwap n n 1 1) y2
        simp only [finCongr_apply, Fin.val_cast, Equiv.refl_apply] at hy1 hy3 hx2
        change (finAddCongr (midSwap n n 1 1) (Equiv.refl (Fin (n + 1))) x1).val =
          (finAddCongr (Equiv.refl (Fin (n + 1))) (midSwap n n 1 1) y2).val
        rw [hx2, hy3]
        simp only [midSwap_val]
        split_ifs at hx1 <;>
          split_ifs at hy1 <;> (try omega) <;>
          split_ifs at hy2 <;> (try omega) <;>
          split_ifs <;> omega
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong htop (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong
            (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_tens _ _))
            (CliffordZXEq.refl _)))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _) (CliffordZXEq.refl _))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp_eq hw) (CliffordZXEq.refl _))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.trans (CliffordZXEq.comp_cong hinv (CliffordZXEq.refl _))
            (CliffordZXEq.id_comp _)))) ?_
      exact CliffordZXEq.tens_comp _ _ _ _
    have hR : CliffordZXEq
        (comp (tens (id (n + 1)) (zCopy (n + 1))) (zCopy (n + 1)))
        (comp (wire ((midSwap n (n + n) 1 (1 + 1)).trans
            (finAddCongr (Equiv.refl (Fin (n + 1))) (midSwap n n 1 1))))
          (tens (comp (tens (id n) (zCopy n)) (zCopy n))
            (comp (tens (id 1) (zSpider 1 2 0)) (zSpider 1 2 0)))) := by
      have hid := CliffordZXEq.symm (CliffordZXEq.id_tens_id n 1)
      have htop : CliffordZXEq (tens (id (n + 1)) (zCopy (n + 1)))
          (comp (tens (id (n + 1)) (wire (midSwap n n 1 1)))
            (comp (wire (midSwap n (n + n) 1 2))
              (comp (tens (tens (id n) (zCopy n)) (tens (id 1) (zSpider 1 2 0)))
                (wire (midSwap n 1 n 1))))) := by
        refine CliffordZXEq.trans (CliffordZXEq.tens_cong
          (CliffordZXEq.symm (CliffordZXEq.id_comp _)) (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)) ?_
        refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
        refine CliffordZXEq.trans (CliffordZXEq.tens_cong hid (CliffordZXEq.refl _)) ?_
        have hnat := CliffordZXEq.midSwap_natural (id n) (zCopy n) (id 1) (zSpider 1 2 0)
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.wire_inv_right (midSwap n n 1 1)))) ?_
        rw [midSwap_symm]
        refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
        exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hnat)
          (CliffordZXEq.refl _)) (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
      have hinv : CliffordZXEq (comp (wire (midSwap n 1 n 1)) (wire (midSwap n n 1 1)))
          (id ((n + n) + 2)) := by
        rw [← midSwap_symm]; exact CliffordZXEq.wire_inv_left _
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) (CliffordZXEq.refl _))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _) (CliffordZXEq.refl _))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.trans (CliffordZXEq.comp_cong hinv (CliffordZXEq.refl _))
            (CliffordZXEq.id_comp _)))) ?_
      exact CliffordZXEq.tens_comp _ _ _ _
    refine CliffordZXEq.trans hL ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm hR)
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.wire_comp _ _)) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong ih CliffordZXEq.zSpider_copy_assoc)

/-- Scalable `zCopy` splits over register sums:
`zCopy (a + b) ≈ wire (midSwap a a b b) ∘ (zCopy a ⊗ zCopy b)`. -/
theorem CliffordZXEq.zCopy_add (a b : ℕ) :
    CliffordZXEq (zCopy (a + b))
      (comp (wire (midSwap a a b b)) (tens (zCopy a) (zCopy b))) := by
  induction b with
  | zero =>
    have hm : midSwap a a 0 0 = Equiv.refl (Fin (a + a)) := by
      apply Equiv.ext; intro k; apply Fin.ext
      change (midSwap a a 0 0 k).val = k.val
      simp only [midSwap_val]; split_ifs <;> omega
    have htz := CliffordZXEq.tens_zero_right (zCopy a)
    have h1 : finCongr (Nat.add_zero (a + a)) = Equiv.refl (Fin (a + a)) := by ext i; rfl
    have h2 : finCongr (Nat.add_zero a) = Equiv.refl (Fin a) := by ext i; rfl
    rw [h1, h2] at htz; rw [hm]
    exact CliffordZXEq.symm (CliffordZXEq.trans htz (CliffordZXEq.comp_id _))
  | succ b ih =>
    have hta := CliffordZXEq.tens_assoc (zCopy a) (zCopy b) (zSpider 1 2 0)
    have h1 : finCongr (Nat.add_assoc a b 1) = Equiv.refl (Fin (a + b + 1)) := by ext i; rfl
    rw [h1] at hta
    have hw : (finAddCongr (midSwap a a b b) (Equiv.refl (Fin 2))).trans
        (midSwap (a + b) (a + b) 1 1) =
        ((finCongr (Nat.add_assoc (a + a) (b + b) 2)).trans
          (finAddCongr (Equiv.refl (Fin (a + a))) (midSwap b b 1 1))).trans
          (midSwap a a (b + 1) (b + 1)) := by
      apply Equiv.ext; intro k; apply Fin.ext
      simp only [Equiv.trans_apply]
      set x1 := finAddCongr (midSwap a a b b) (Equiv.refl (Fin 2)) k
      have hx1 := finAddCongr_val (midSwap a a b b) (Equiv.refl (Fin 2)) k
      have hx2 := midSwap_val (a + b) (a + b) 1 1 x1
      set y1 := finCongr (Nat.add_assoc (a + a) (b + b) 2) k
      have hy1 : y1.val = k.val := by simp [y1]
      set y2 := finAddCongr (Equiv.refl (Fin (a + a))) (midSwap b b 1 1) y1
      have hy2 := finAddCongr_val (Equiv.refl (Fin (a + a))) (midSwap b b 1 1) y1
      have hy3 := midSwap_val a a (b + 1) (b + 1) y2
      simp only [Equiv.refl_apply, midSwap_val, hy1] at hx1 hy2
      change (midSwap (a + b) (a + b) 1 1 x1).val = (midSwap a a (b + 1) (b + 1) y2).val
      rw [hx2, hy3]
      split_ifs at hx1 <;>
        split_ifs at hy2 <;> (try omega) <;>
        split_ifs <;> omega
    have hstep : CliffordZXEq
        (comp (wire (midSwap (a + b) (a + b) 1 1)) (tens (zCopy (a + b)) (zSpider 1 2 0)))
        (comp (wire (midSwap a a (b + 1) (b + 1)))
          (tens (m₁ := a) (m₂ := b + 1) (zCopy a)
            (comp (wire (midSwap b b 1 1)) (tens (zCopy b) (zSpider 1 2 0))))) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.tens_cong ih (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
          (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.wire_comp_eq hw)) (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_comp _ _)) (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_comp _ _)) (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans hta (CliffordZXEq.comp_id _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _)) ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.refl _))
    exact hstep

/-- Scalable bialgebra law:
`zCopy n ∘ xAdd n ≈ (xAdd n ⊗ xAdd n) ∘ wire (midSwap n n n n) ∘ (zCopy n ⊗ zCopy n)`. -/
theorem CliffordZXEq.zCopy_xAdd (n : ℕ) :
    CliffordZXEq (comp (zCopy n) (xAdd n))
      (comp (tens (xAdd n) (xAdd n))
        (comp (wire (midSwap n n n n)) (tens (zCopy n) (zCopy n)))) := by
  induction n with
  | zero =>
    have hm : midSwap 0 0 0 0 = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [hm]
    exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.symm (CliffordZXEq.trans
        (CliffordZXEq.comp_cong (CliffordZXEq.id_tens_id 0 0)
          (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.id_tens_id 0 0)))
        (CliffordZXEq.id_comp _)))
  | succ n ih =>
    have hL : CliffordZXEq (comp (zCopy (n + 1)) (xAdd (n + 1)))
        (comp (wire (midSwap n n 1 1))
          (comp (tens (comp (zCopy n) (xAdd n)) (comp (zSpider 1 2 0) (xSpider 2 1 0)))
            (wire (midSwap n 1 n 1)))) := by
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      exact CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.comp_cong (CliffordZXEq.tens_comp _ _ _ _) (CliffordZXEq.refl _))
    refine CliffordZXEq.trans hL ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong ih CliffordZXEq.bialgebra)
        (CliffordZXEq.refl _))) ?_
    rw [← midSwap_ones]
    have hsplit : CliffordZXEq
        (tens
          (comp (tens (xAdd n) (xAdd n))
            (comp (wire (midSwap n n n n)) (tens (zCopy n) (zCopy n))))
          (comp (tens (xSpider 2 1 0) (xSpider 2 1 0))
            (comp (wire (midSwap 1 1 1 1)) (tens (zSpider 1 2 0) (zSpider 1 2 0)))))
        (comp (tens (tens (xAdd n) (xAdd n)) (tens (xSpider 2 1 0) (xSpider 2 1 0)))
          (comp (wire (finAddCongr (midSwap n n n n) (midSwap 1 1 1 1)))
            (tens (tens (zCopy n) (zCopy n)) (tens (zSpider 1 2 0) (zSpider 1 2 0))))) := by
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) (CliffordZXEq.refl _)
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong hsplit (CliffordZXEq.refl _))) ?_
    have hnatX := CliffordZXEq.midSwap_natural (xAdd n) (xAdd n) (xSpider 2 1 0) (xSpider 2 1 0)
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.comp_assoc _ _ _)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.comp_cong hnatX (CliffordZXEq.refl _)) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    have hnatZ' : CliffordZXEq
        (comp (tens (tens (zCopy n) (zCopy n)) (tens (zSpider 1 2 0) (zSpider 1 2 0)))
          (wire (midSwap n 1 n 1)))
        (comp (wire (midSwap (n + n) 2 (n + n) 2))
          (tens (tens (zCopy n) (zSpider 1 2 0)) (tens (zCopy n) (zSpider 1 2 0)))) :=
      CliffordZXEq.symm
        (CliffordZXEq.midSwap_natural (zCopy n) (zSpider 1 2 0) (zCopy n) (zSpider 1 2 0))
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hnatZ')))) ?_
    have hRHS_X : CliffordZXEq (tens (xAdd (n + 1)) (xAdd (n + 1)))
        (comp (tens (tens (xAdd n) (xSpider 2 1 0)) (tens (xAdd n) (xSpider 2 1 0)))
          (wire (finAddCongr (midSwap n 1 n 1) (midSwap n 1 n 1)))) :=
      CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_tens _ _))
    have hRHS_Z : CliffordZXEq (tens (zCopy (n + 1)) (zCopy (n + 1)))
        (comp (wire (finAddCongr (midSwap n n 1 1) (midSwap n n 1 1)))
          (tens (tens (zCopy n) (zSpider 1 2 0)) (tens (zCopy n) (zSpider 1 2 0)))) :=
      CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
        (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) (CliffordZXEq.refl _))
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm
      (CliffordZXEq.comp_cong hRHS_X (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hRHS_Z)))
    refine CliffordZXEq.trans ?_ (CliffordZXEq.comp_assoc _ _ _)
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
    refine CliffordZXEq.comp_cong ?_ (CliffordZXEq.refl _)
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.wire_comp _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.wire_comp _ _) ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.wire_comp _ _)))
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.wire_comp _ _))
    refine CliffordZXEq.wire_congr ?_
    apply Equiv.ext; intro k; apply Fin.ext
    simp only [Equiv.trans_apply]
    set x1 := midSwap (n + n) 2 (n + n) 2 k
    have hx1 : x1.val = _ := midSwap_val (n + n) 2 (n + n) 2 k
    set x2 := finAddCongr (midSwap n n n n) (midSwap 1 1 1 1) x1
    have hx2 : x2.val = _ := finAddCongr_val (midSwap n n n n) (midSwap 1 1 1 1) x1
    have hx3 := midSwap_val (n + n) (n + n) 2 2 x2
    set y1 := finAddCongr (midSwap n n 1 1) (midSwap n n 1 1) k
    have hy1 : y1.val = _ := finAddCongr_val (midSwap n n 1 1) (midSwap n n 1 1) k
    set y2 := midSwap (n + 1) (n + 1) (n + 1) (n + 1) y1
    have hy2 : y2.val = _ := midSwap_val (n + 1) (n + 1) (n + 1) (n + 1) y1
    have hy3 := finAddCongr_val (midSwap n 1 n 1) (midSwap n 1 n 1) y2
    change (midSwap (n + n) (n + n) 2 2 x2).val =
      (finAddCongr (midSwap n 1 n 1) (midSwap n 1 n 1) y2).val
    rw [hx3, hy3]
    have hk_cases : k.val < n ∨ (n ≤ k.val ∧ k.val < 2 * n) ∨ k.val = 2 * n ∨
        k.val = 2 * n + 1 ∨ (2 * n + 2 ≤ k.val ∧ k.val < 3 * n + 2) ∨
        (3 * n + 2 ≤ k.val ∧ k.val < 4 * n + 2) ∨ k.val = 4 * n + 2 ∨
        k.val = 4 * n + 3 := by omega
    rcases hk_cases with h | h | h | h | h | h | h | h <;>
    · split_ifs at hx1 <;> (try omega)
      split_ifs at hx2 <;> (try omega)
      rw [midSwap_val] at hx2; dsimp only at hx2
      split_ifs at hx2 <;> (try omega)
      split_ifs at hy1 <;> (try omega)
      rw [midSwap_val] at hy1; dsimp only at hy1
      split_ifs at hy1 <;> (try omega)
      split_ifs at hy2 <;> (try omega)
      split_ifs <;> (try omega)
      rw [midSwap_val]; dsimp only
      split_ifs <;> omega

/-- `zMerge n ∘ (zStateLayer n 0 ⊗ zStateLayer n 0) ≈ zStateLayer n 0`. -/
theorem CliffordZXEq.zMerge_zStateLayer (n : ℕ) :
    CliffordZXEq
      (comp (zMerge n)
        (comp (tens (zStateLayer n 0) (zStateLayer n 0)) (wire (finCongr (Nat.add_zero 0)))))
      (zStateLayer n 0) := by
  induction n with
  | zero =>
    have h0 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [h0]
    exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.id_tens_id 0 0))
  | succ n ih =>
    have h0 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have h1 : CliffordZXEq
        (comp (zSpider 2 1 0)
          (comp (tens (zSpider 0 1 0) (zSpider 0 1 0)) (wire (finCongr (Nat.add_zero 0)))))
        (zSpider 0 1 0) := by
      have hf1 : CliffordZXEq (comp (zSpider 2 1 0) (tens (zSpider 0 1 0) (id 1)))
          (comp (zSpider 1 1 0) (wire (finCongr (Nat.zero_add 1)))) := by
        have hf := CliffordZXEq.zSpider_fuse 0 0 1 1 0 0
        have hz := CliffordZXEq.tens_zero_left (zSpider 2 1 0)
        have ha0 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
        have ha2 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
        have ha_ass : finCongr (Nat.add_assoc 0 1 1) = Equiv.refl (Fin 2) := by
          ext i; fin_cases i <;> rfl
        rw [ha0, ha2] at hz; rw [ha_ass] at hf; rw [ha0]
        have hf' : CliffordZXEq
            (comp (tens (id 0) (zSpider 2 1 0)) (comp (wire (Equiv.refl (Fin 2)))
              (tens (zSpider 0 1 0) (id 1))))
            (zSpider 1 1 0) := by simpa using hf
        refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.comp_id _))
        exact CliffordZXEq.trans
          (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.trans
            (CliffordZXEq.symm (CliffordZXEq.id_comp _))
            (CliffordZXEq.trans hz (CliffordZXEq.comp_id _)))) (CliffordZXEq.refl _))
          (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.id_comp _))) hf')
      have ha0 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
      rw [h0]
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_id _)) ?_
      have hsp : CliffordZXEq (tens (zSpider 0 1 0) (zSpider 0 1 0))
          (comp (tens (zSpider 0 1 0) (id 1)) (tens (id 0) (zSpider 0 1 0))) :=
        CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hsp) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong hf1 (CliffordZXEq.refl _)) ?_
      rw [ha0]
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.comp_id _) CliffordZXEq.zSpider_id)
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
      have hz0 := CliffordZXEq.tens_zero_left (zSpider 0 1 0)
      have hb0 : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      rw [ha0, hb0] at hz0
      exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans hz0 (CliffordZXEq.comp_id _))
    have hnat := CliffordZXEq.midSwap_natural (zStateLayer n 0) (zSpider 0 1 0)
      (zStateLayer n 0) (zSpider 0 1 0)
    have h0m : midSwap 0 0 0 0 = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [h0m] at hnat
    have hstep : CliffordZXEq
        (comp (comp (tens (zMerge n) (zSpider 2 1 0)) (wire (midSwap n 1 n 1)))
          (comp (tens (comp (tens (zStateLayer n 0) (zSpider 0 1 0))
              (wire (finCongr (Nat.add_zero 0))))
            (comp (tens (zStateLayer n 0) (zSpider 0 1 0)) (wire (finCongr (Nat.add_zero 0)))))
            (wire (finCongr (Nat.add_zero 0)))))
        (comp (tens (zStateLayer n 0) (zSpider 0 1 0)) (wire (finCongr (Nat.add_zero 0)))) := by
      rw [h0]
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_id _)
          (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.comp_id _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans hnat (CliffordZXEq.comp_id _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.comp_id _))
      have ih' : CliffordZXEq (comp (zMerge n) (tens (zStateLayer n 0) (zStateLayer n 0)))
          (zStateLayer n 0) := by
        rw [h0] at ih
        exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.comp_id _))) ih
      have h1' : CliffordZXEq (comp (zSpider 2 1 0) (tens (zSpider 0 1 0) (zSpider 0 1 0)))
          (zSpider 0 1 0) := by
        rw [h0] at h1
        exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.comp_id _))) h1
      exact CliffordZXEq.tens_cong ih' h1'
    exact hstep

end ZXDiagram

end Papers.arxiv_2404_07828
