module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "Weak
   Freiman isomorphisms and sequencings of small sets", arXiv:2407.15785v2,
   https://arxiv.org/abs/2407.15785v2, DOI: https://doi.org/10.1016/j.disc.2026.115077. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15785.MinkowskiBand

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak Freiman Embedding of Dicyclic Subsets into `ℤ ⋊ ZMod 4`

Formalization of Proposition 3.9 in Section 3.2 of Costa–Della Fiore
(`arXiv:2407.15785`): every finite subset `S ⊆ QuaternionGroup m` (`0 < m`) whose prime factors
of `m` all exceed `S.card ^ S.card` is `(S.card - 1)`-weakly Freiman isomorphic to a finite
subset `S'` of `(Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))` of the same
cardinality with `1 ∈ S' ↔ 1 ∈ S`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_15785

open Multiplicative (toAdd ofAdd)

private lemma q_a_pow {m : ℕ} (i : ZMod (2 * m)) (k : ℕ) :
    (QuaternionGroup.a i : QuaternionGroup m) ^ k =
      QuaternionGroup.a (i * (k : ZMod (2 * m))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

private lemma q_inv_a {m : ℕ} (i : ZMod (2 * m)) :
    (QuaternionGroup.a i : QuaternionGroup m)⁻¹ = QuaternionGroup.a (-i) :=
  inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a, add_neg_cancel,
    QuaternionGroup.a_zero])

private lemma q_a_zpow {m : ℕ} (i : ZMod (2 * m)) (k : ℤ) :
    (QuaternionGroup.a i : QuaternionGroup m) ^ k =
      QuaternionGroup.a (i * (k : ZMod (2 * m))) := by
  cases k with
  | ofNat n => simp [q_a_pow]
  | negSucc n => rw [zpow_negSucc, q_a_pow, q_inv_a]; congr 1; push_cast; ring

private lemma zmod4_eq_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have hx : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  exact hx x

private lemma mult_zmod4_cases (d : Multiplicative (ZMod 4)) :
    d = 1 ∨ d = ofAdd 1 ∨ d = ofAdd 2 ∨ d = ofAdd 3 := by
  rcases zmod4_eq_cases (toAdd d) with h | h | h | h
  · exact Or.inl (toAdd.injective (by simpa using h))
  · exact Or.inr (Or.inl (toAdd.injective (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inl (toAdd.injective (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inr (toAdd.injective (by simpa using h))))

/-! ### 4. Weak Freiman Embedding of Dicyclic Subsets into `ℤ ⋊ ZMod 4` (Proposition 3.9) -/

private def qIdx {m : ℕ} : QuaternionGroup m → ZMod (2 * m)
  | QuaternionGroup.a i => i
  | QuaternionGroup.xa i => i

private noncomputable def sigmaOfAlpha {m : ℕ} (α : ZMod (2 * m) ≃+ ZMod (2 * m))
    (hα_m : α (m : ZMod (2 * m)) = (m : ZMod (2 * m)))
    (hα_mul : ∀ x y : ZMod (2 * m), α (x * y) = α x * y) :
    QuaternionGroup m ≃* QuaternionGroup m :=
  let u : ZMod (2 * m) := α 1
  let v : ZMod (2 * m) := α.symm 1
  have hα_eq (y : ZMod (2 * m)) : α y = u * y := by rw [← hα_mul 1 y, one_mul]
  have huv : u * v = 1 := by rw [← hα_eq v, α.apply_symm_apply]
  have hvu : v * u = 1 := mul_comm u v ▸ huv
  have hαs_eq (y : ZMod (2 * m)) : α.symm y = v * y := by
    apply α.injective
    rw [α.apply_symm_apply, hα_eq (v * y), ← mul_assoc, huv, one_mul]
  have hvm : v * (m : ZMod (2 * m)) = (m : ZMod (2 * m)) := by
    calc v * (m : ZMod (2 * m)) = v * (u * m) := by rw [← hα_eq, hα_m]
      _ = (v * u) * m := by ring
      _ = m := by rw [hvu, one_mul]
  have hc₁ : (QuaternionGroup.a u : QuaternionGroup m) ^ (2 * m) = 1 := by
    rw [q_a_pow, ZMod.natCast_self, mul_zero, QuaternionGroup.a_zero]
  have hx₁ : (QuaternionGroup.xa 0 : QuaternionGroup m) ^ 2 =
      (QuaternionGroup.a u : QuaternionGroup m) ^ m := by
    rw [QuaternionGroup.xa_sq, q_a_pow]
    congr 1
    exact ((hα_eq (m : ZMod (2 * m))).symm.trans hα_m).symm
  have hconj₁ : QuaternionGroup.xa 0 * QuaternionGroup.a u *
      (QuaternionGroup.xa 0 : QuaternionGroup m)⁻¹ =
      (QuaternionGroup.a u : QuaternionGroup m)⁻¹ :=
    TauCeti.conj_eq_inv_of_notMem_quaternionRotations (TauCeti.xa_notMem_quaternionRotations 0)
      (TauCeti.a_mem_quaternionRotations u)
  let f := QuaternionGroup.liftHom hc₁ hx₁ hconj₁
  have hc₂ : (QuaternionGroup.a v : QuaternionGroup m) ^ (2 * m) = 1 := by
    rw [q_a_pow, ZMod.natCast_self, mul_zero, QuaternionGroup.a_zero]
  have hx₂ : (QuaternionGroup.xa 0 : QuaternionGroup m) ^ 2 =
      (QuaternionGroup.a v : QuaternionGroup m) ^ m := by
    rw [QuaternionGroup.xa_sq, q_a_pow, hvm]
  have hconj₂ : QuaternionGroup.xa 0 * QuaternionGroup.a v *
      (QuaternionGroup.xa 0 : QuaternionGroup m)⁻¹ =
      (QuaternionGroup.a v : QuaternionGroup m)⁻¹ :=
    TauCeti.conj_eq_inv_of_notMem_quaternionRotations (TauCeti.xa_notMem_quaternionRotations 0)
      (TauCeti.a_mem_quaternionRotations v)
  let g := QuaternionGroup.liftHom hc₂ hx₂ hconj₂
  have hf_a (i : ZMod (2 * m)) : f (QuaternionGroup.a i) = QuaternionGroup.a (α i) := by
    rw [QuaternionGroup.liftHom_a, q_a_zpow, ZMod.intCast_zmod_cast, ← hα_eq i]
  have hf_xa (i : ZMod (2 * m)) : f (QuaternionGroup.xa i) = QuaternionGroup.xa (α i) := by
    rw [QuaternionGroup.liftHom_xa, q_a_zpow, ZMod.intCast_zmod_cast, ← hα_eq i,
      QuaternionGroup.xa_mul_a, zero_add]
  have hg_a (i : ZMod (2 * m)) : g (QuaternionGroup.a i) = QuaternionGroup.a (α.symm i) := by
    rw [QuaternionGroup.liftHom_a, q_a_zpow, ZMod.intCast_zmod_cast, ← hαs_eq i]
  have hg_xa (i : ZMod (2 * m)) : g (QuaternionGroup.xa i) = QuaternionGroup.xa (α.symm i) := by
    rw [QuaternionGroup.liftHom_xa, q_a_zpow, ZMod.intCast_zmod_cast, ← hαs_eq i,
      QuaternionGroup.xa_mul_a, zero_add]
  { toFun := f
    invFun := g
    left_inv := fun q ↦ by cases q <;> simp [hf_a, hf_xa, hg_a, hg_xa]
    right_inv := fun q ↦ by cases q <;> simp [hf_a, hf_xa, hg_a, hg_xa]
    map_mul' := f.map_mul }

private lemma sigmaOfAlpha_a {m : ℕ} (α : ZMod (2 * m) ≃+ ZMod (2 * m))
    (hα_m : α (m : ZMod (2 * m)) = (m : ZMod (2 * m)))
    (hα_mul : ∀ x y : ZMod (2 * m), α (x * y) = α x * y) (i : ZMod (2 * m)) :
    sigmaOfAlpha α hα_m hα_mul (QuaternionGroup.a i) = QuaternionGroup.a (α i) := by
  change QuaternionGroup.liftHom _ _ _ (QuaternionGroup.a i) = _
  rw [QuaternionGroup.liftHom_a, q_a_zpow, ZMod.intCast_zmod_cast, ← hα_mul 1 i, one_mul]

private lemma sigmaOfAlpha_xa {m : ℕ} (α : ZMod (2 * m) ≃+ ZMod (2 * m))
    (hα_m : α (m : ZMod (2 * m)) = (m : ZMod (2 * m)))
    (hα_mul : ∀ x y : ZMod (2 * m), α (x * y) = α x * y) (i : ZMod (2 * m)) :
    sigmaOfAlpha α hα_m hα_mul (QuaternionGroup.xa i) = QuaternionGroup.xa (α i) := by
  change QuaternionGroup.liftHom _ _ _ (QuaternionGroup.xa i) = _
  rw [QuaternionGroup.liftHom_xa, q_a_zpow, ZMod.intCast_zmod_cast, ← hα_mul 1 i, one_mul,
    QuaternionGroup.xa_mul_a, zero_add]

private def dicyclicProjLeft (m : ℕ) : Multiplicative ℤ →* QuaternionGroup m where
  toFun t := QuaternionGroup.a ((toAdd t : ℤ) : ZMod (2 * m))
  map_one' := by simp [QuaternionGroup.a_zero]
  map_mul' t₁ t₂ := by simp [QuaternionGroup.a_mul_a]

private lemma dicyclicProjLeft_apply (m : ℕ) (t : Multiplicative ℤ) :
    dicyclicProjLeft m t = QuaternionGroup.a ((toAdd t : ℤ) : ZMod (2 * m)) :=
  rfl

private def dicyclicProjRight (m : ℕ) : Multiplicative (ZMod 4) →* QuaternionGroup m where
  toFun d := (QuaternionGroup.xa 0 : QuaternionGroup m) ^ (toAdd d).val
  map_one' := by simp
  map_mul' d₁ d₂ := by
    have hpow : ∀ n : ℕ,
        (QuaternionGroup.xa 0 : QuaternionGroup m) ^ (n % 4) =
          (QuaternionGroup.xa 0 : QuaternionGroup m) ^ n := fun n ↦ by
      conv_rhs =>
        rw [← Nat.div_add_mod n 4, pow_add, pow_mul, QuaternionGroup.xa_pow_four, one_pow,
          one_mul]
    rw [toAdd_mul, ZMod.val_add, hpow, pow_add]

private lemma dicyclicProjRight_apply (m : ℕ) (d : Multiplicative (ZMod 4)) :
    dicyclicProjRight m d = (QuaternionGroup.xa 0 : QuaternionGroup m) ^ (toAdd d).val :=
  rfl

private def dicyclicProjHom (m : ℕ) :
    (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4)) →* QuaternionGroup m :=
  SemidirectProduct.lift (dicyclicProjLeft m) (dicyclicProjRight m) fun g ↦ by
    refine MonoidHom.ext fun t ↦ ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      dicyclicProjLeft_apply, dicyclicProjRight_apply]
    rcases mult_zmod4_cases g with rfl | rfl | rfl | rfl
    · rw [map_one, MulAut.one_apply, toAdd_one, ZMod.val_zero, pow_zero,
        inv_one, one_mul, mul_one]
    · have h1 : (1 : ZMod 4).val = 1 := by decide
      rw [dicyclicAction_ofAdd_one, invAut_apply, toAdd_inv, Int.cast_neg, toAdd_ofAdd, h1,
        pow_one, eq_mul_inv_iff_mul_eq, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a,
        zero_add, zero_sub, neg_neg]
    · have h2 : (2 : ZMod 4).val = 2 := by decide
      rw [dicyclicAction_def, toAdd_ofAdd, h2,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 2 % 2 = 0) h), MulAut.one_apply,
        QuaternionGroup.xa_sq, q_inv_a, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a]
      congr 1; ring
    · have h3 : (3 : ZMod 4).val = 3 := by decide
      rw [dicyclicAction_def, toAdd_ofAdd, h3,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), invAut_apply,
        toAdd_inv, Int.cast_neg]
      have hconj := TauCeti.conj_eq_inv_of_notMem_quaternionRotations
        (s := (QuaternionGroup.xa 0 : QuaternionGroup m) ^ 3)
        (g := QuaternionGroup.a ((toAdd t : ℤ) : ZMod (2 * m)))
        (by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, QuaternionGroup.xa_sq,
            QuaternionGroup.a_mul_xa]
          exact TauCeti.xa_notMem_quaternionRotations _)
        (TauCeti.a_mem_quaternionRotations _)
      rw [hconj, q_inv_a]

private lemma dicyclicProjHom_inr_mul_inl {m : ℕ} (δ₁ : ZMod 4) (δ₂ : ℤ) :
    dicyclicProjHom m
      (SemidirectProduct.inr (ofAdd δ₁) * SemidirectProduct.inl (ofAdd δ₂)) =
      (QuaternionGroup.xa 0 : QuaternionGroup m) ^ δ₁.val *
        QuaternionGroup.a (δ₂ : ZMod (2 * m)) := by
  dsimp only [dicyclicProjHom]
  rw [map_mul, SemidirectProduct.lift_inr, SemidirectProduct.lift_inl,
    dicyclicProjRight_apply, dicyclicProjLeft_apply, toAdd_ofAdd, toAdd_ofAdd]

private lemma abs_toAdd_left_inr_mul_inl (δ₁ : ZMod 4) (δ₂ : ℤ) :
    |toAdd (SemidirectProduct.inr (φ := dicyclicAction) (ofAdd δ₁) *
        SemidirectProduct.inl (ofAdd δ₂)).left| = |δ₂| := by
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, one_mul,
    SemidirectProduct.right_inr, SemidirectProduct.left_inl, dicyclicAction_apply, toAdd_ofAdd]
  split_ifs <;> simp

private lemma dicyclicProjHom_eq_one_imp {m : ℕ} (hm_pos : 0 < m)
    {z : (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))}
    (hz_abs : |toAdd z.left| < (m : ℤ)) (hz_proj : dicyclicProjHom m z = 1) : z = 1 := by
  rcases z with ⟨l, r⟩
  have hz_eq : dicyclicProjHom m ⟨l, r⟩ =
      QuaternionGroup.a ((toAdd l : ℤ) : ZMod (2 * m)) *
        (QuaternionGroup.xa 0 : QuaternionGroup m) ^ (toAdd r).val := rfl
  rw [hz_eq, QuaternionGroup.one_def] at hz_proj
  set X : ℤ := toAdd l
  change |X| < (m : ℤ) at hz_abs
  rcases mult_zmod4_cases r with rfl | rfl | rfl | rfl
  · rw [toAdd_one, ZMod.val_zero, pow_zero, mul_one] at hz_proj
    injection hz_proj with hX0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hX0
    have hX_zero : X = 0 := Int.eq_zero_of_abs_lt_dvd hX0 (by omega)
    ext
    · simpa [X] using hX_zero
    · rfl
  · have h1 : (1 : ZMod 4).val = 1 := by decide
    rw [toAdd_ofAdd, h1, pow_one, QuaternionGroup.a_mul_xa] at hz_proj
    cases hz_proj
  · have h2 : (2 : ZMod 4).val = 2 := by decide
    rw [toAdd_ofAdd, h2, QuaternionGroup.xa_sq, QuaternionGroup.a_mul_a] at hz_proj
    injection hz_proj with hXm0'
    have hXm0 : ((X + m : ℤ) : ZMod (2 * m)) = 0 := by push_cast; exact hXm0'
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hXm0
    have hX_bd := abs_lt.mp hz_abs
    have hlt : |X + m| < (2 * m : ℤ) := by rw [abs_lt]; constructor <;> omega
    have hzero : X + m = 0 := Int.eq_zero_of_abs_lt_dvd hXm0 hlt
    have hX_neg : X = -m := by omega
    rw [hX_neg, abs_neg, abs_of_pos (by exact_mod_cast hm_pos)] at hz_abs
    omega
  · have h3 : (3 : ZMod 4).val = 3 := by decide
    rw [toAdd_ofAdd, h3, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, QuaternionGroup.xa_sq,
      ← mul_assoc, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa] at hz_proj
    cases hz_proj

private lemma local_list_ofFn_map_prod {V W : Type*} [Monoid V] [Monoid W]
    (f : V →* W) {n : ℕ} (c : Fin n → V) :
    (List.ofFn (f ∘ c)).prod = f (List.ofFn c).prod := by
  rw [List.ofFn_eq_map, ← List.map_map, ← List.ofFn_eq_map, map_list_prod]

/-- Every finite subset `S ⊆ QuaternionGroup m` (`0 < m`) whose prime factors of `m` all exceed
`S.card ^ S.card` is `(S.card - 1)`-weakly Freiman isomorphic to a finite subset `S'` of
`(Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))` of the same cardinality with
`1 ∈ S' ↔ 1 ∈ S`. -/
theorem quaternionGroup_areWeakMulFreimanIso_semidirect {m : ℕ} (hm_pos : 0 < m)
    (S : Finset (QuaternionGroup m)) (hm : ∀ p ∈ m.primeFactors, S.card ^ S.card < p) :
    ∃ S' : Finset ((Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4))),
      S'.card = S.card ∧ ((1 : _) ∈ S' ↔ (1 : QuaternionGroup m) ∈ S) ∧
      AreWeakMulFreimanIso (S.card - 1) (S : Set (QuaternionGroup m))
        (S' : Set ((Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4)))) := by
  by_cases hk2 : 2 ≤ S.card
  · let S_idx : Finset (ZMod (2 * m)) := S.image qIdx
    have hidx_le : S_idx.card ≤ S.card := Finset.card_image_le
    obtain ⟨α, hα_m, hα_mul, hα_band⟩ :=
      exists_addEquiv_zmod_two_mul_band_aux hm_pos S_idx hidx_le hk2 hm
    let σ := sigmaOfAlpha α hα_m hα_mul
    have hex_z : ∀ w ∈ S,
        ∃ z : (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4)),
          dicyclicProjHom m z = σ w ∧ |toAdd z.left| ≤ (m / S.card : ℤ) := by
      intro w hw
      have hi_mem : qIdx w ∈ S_idx := Finset.mem_image_of_mem qIdx hw
      obtain ⟨b, hb_abs, hb_eq⟩ := hα_band (qIdx w) hi_mem
      cases w with
      | a j =>
        change α j = _ ∨ α j = _ at hb_eq
        rcases hb_eq with hbj | hbj
        · refine ⟨SemidirectProduct.inr (ofAdd 0) * SemidirectProduct.inl (ofAdd b), ?_, ?_⟩
          · rw [dicyclicProjHom_inr_mul_inl, sigmaOfAlpha_a, hbj]
            simp
          · rw [abs_toAdd_left_inr_mul_inl]; exact hb_abs
        · refine ⟨SemidirectProduct.inr (ofAdd 2) * SemidirectProduct.inl (ofAdd b), ?_, ?_⟩
          · rw [dicyclicProjHom_inr_mul_inl, sigmaOfAlpha_a, hbj, ZMod.val_two_eq_two_mod,
              QuaternionGroup.xa_sq, QuaternionGroup.a_mul_a]
          · rw [abs_toAdd_left_inr_mul_inl]; exact hb_abs
      | xa j =>
        change α j = _ ∨ α j = _ at hb_eq
        rcases hb_eq with hbj | hbj
        · refine ⟨SemidirectProduct.inr (ofAdd 1) * SemidirectProduct.inl (ofAdd b), ?_, ?_⟩
          · have h1 : (1 : ZMod 4).val = 1 := by decide
            rw [dicyclicProjHom_inr_mul_inl, sigmaOfAlpha_xa, hbj, h1, pow_one,
              QuaternionGroup.xa_mul_a, zero_add]
          · rw [abs_toAdd_left_inr_mul_inl]; exact hb_abs
        · refine ⟨SemidirectProduct.inr (ofAdd 3) * SemidirectProduct.inl (ofAdd b), ?_, ?_⟩
          · rw [dicyclicProjHom_inr_mul_inl, sigmaOfAlpha_xa, hbj]
            have h3 : (3 : ZMod 4).val = 3 := by decide
            rw [h3, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, QuaternionGroup.xa_sq,
              QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, zero_sub]
            congr 1
            rw [show -(m : ZMod (2 * m)) = (m : ZMod (2 * m)) from neg_eq_iff_add_eq_zero.mpr (by
              rw [show (m : ZMod (2 * m)) + m = ((2 * m : ℕ) : ZMod (2 * m)) by push_cast; ring,
                ZMod.natCast_self])]
          · rw [abs_toAdd_left_inr_mul_inl]; exact hb_abs
    classical
    let ψ : QuaternionGroup m →
        (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4)) := fun w ↦
      if w = 1 then 1 else if hw : w ∈ S then (hex_z w hw).choose else 1
    have hψ_proj : ∀ w ∈ S, dicyclicProjHom m (ψ w) = σ w := by
      intro w hw
      by_cases hw1 : w = 1
      · subst hw1; simp [ψ]
      · simp only [ψ, hw1, ↓reduceIte, hw, ↓reduceDIte]
        exact (hex_z w hw).choose_spec.1
    have hψ_abs : ∀ w ∈ S, |toAdd (ψ w).left| ≤ (m / S.card : ℤ) := by
      intro w hw
      by_cases hw1 : w = 1
      · subst hw1
        simp only [ψ, ↓reduceIte, SemidirectProduct.one_left, toAdd_one, abs_zero]
        exact Int.ediv_nonneg (by omega) (by omega)
      · simp only [ψ, hw1, ↓reduceIte, hw, ↓reduceDIte]
        exact (hex_z w hw).choose_spec.2
    have hψ_inj : Set.InjOn ψ (S : Set (QuaternionGroup m)) := fun w₁ hw₁ w₂ hw₂ hweq ↦
      σ.injective (by rw [← hψ_proj w₁ hw₁, ← hψ_proj w₂ hw₂, hweq])
    refine ⟨S.image ψ, Finset.card_image_of_injOn hψ_inj, ?_, ?_⟩
    · constructor
      · intro h1
        obtain ⟨w, hw, hψw⟩ := Finset.mem_image.mp h1
        have hw1 : w = 1 := σ.injective (by rw [← hψ_proj w hw, hψw, map_one, map_one])
        exact hw1 ▸ hw
      · exact fun h1 ↦ Finset.mem_image.mpr ⟨1, h1, by simp [ψ]⟩
    · rw [areWeakMulFreimanIso_iff]
      refine ⟨ψ, (isWeakMulFreimanIso_iff _ _ _ _).mpr ⟨?_, fun ℓ hℓ a _ ha ↦ ?_⟩⟩
      · rw [Finset.coe_image]; exact hψ_inj.bijOn_image
      · constructor
        · intro hprod
          have hcomp : (σ.toMonoidHom : QuaternionGroup m → QuaternionGroup m) ∘ a =
              dicyclicProjHom m ∘ (ψ ∘ a) := funext fun i ↦ (hψ_proj (a i) (ha i)).symm
          have hσprod : σ (List.ofFn a).prod = 1 := by
            change σ.toMonoidHom (List.ofFn a).prod = 1
            rw [← local_list_ofFn_map_prod σ.toMonoidHom a, hcomp,
              local_list_ofFn_map_prod (dicyclicProjHom m) (ψ ∘ a), hprod, map_one]
          exact σ.injective (hσprod.trans (map_one σ).symm)
        · intro hprod
          have hcomp : dicyclicProjHom m ∘ (ψ ∘ a) =
              (σ.toMonoidHom : QuaternionGroup m → QuaternionGroup m) ∘ a :=
            funext fun i ↦ hψ_proj (a i) (ha i)
          have hproj : dicyclicProjHom m (List.ofFn (ψ ∘ a)).prod = 1 := by
            rw [← local_list_ofFn_map_prod (dicyclicProjHom m) (ψ ∘ a), hcomp,
              local_list_ofFn_map_prod σ.toMonoidHom a]
            change σ (List.ofFn a).prod = 1
            rw [hprod, map_one]
          have habs : |toAdd (List.ofFn (ψ ∘ a)).prod.left| < (m : ℤ) := by
            rw [dicyclicAction_hasSignAction.toAdd_list_ofFn_prod_left]
            calc |∑ i : Fin ℓ, signCoeff dicyclicAction
                  ((List.ofFn fun j ↦ ((ψ ∘ a) j).right).take i.1).prod •
                    toAdd ((ψ ∘ a) i).left|
                ≤ ∑ i : Fin ℓ, |signCoeff dicyclicAction
                    ((List.ofFn fun j ↦ ((ψ ∘ a) j).right).take i.1).prod •
                      toAdd ((ψ ∘ a) i).left| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ i : Fin ℓ, |toAdd (ψ (a i)).left| := Finset.sum_congr rfl fun i _ ↦ by
                  simp only [Function.comp_apply, zsmul_eq_mul, signCoeff_apply]
                  split_ifs <;> simp
              _ ≤ ∑ _ : Fin ℓ, (m / S.card : ℤ) :=
                  Finset.sum_le_sum fun i _ ↦ hψ_abs (a i) (ha i)
              _ = (ℓ : ℤ) * (m / S.card : ℤ) := by simp
              _ ≤ ((S.card - 1 : ℕ) : ℤ) * (m / S.card : ℤ) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ) (by positivity)
              _ < (m : ℤ) := by
                  norm_cast
                  rcases Nat.eq_zero_or_pos (m / S.card) with h0 | hpos
                  · simp [h0, hm_pos]
                  · exact (Nat.mul_lt_mul_of_pos_right (by omega) hpos).trans_le
                      (Nat.mul_div_le m S.card)
          exact dicyclicProjHom_eq_one_imp hm_pos habs hproj
  · have hk1 : S.card ≤ 1 := by omega
    rw [show S.card - 1 = 0 by omega]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      refine ⟨∅, rfl, by simp, ?_⟩
      rw [areWeakMulFreimanIso_iff]
      refine ⟨fun _ ↦ 1, (isWeakMulFreimanIso_iff _ _ _ _).mpr ⟨?_, fun ℓ hℓ a _ _ ↦ ?_⟩⟩
      · simp only [Finset.coe_empty]
        exact ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
      · obtain rfl : ℓ = 0 := by omega
        simp
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
      classical
      let z₀ : (Multiplicative ℤ) ⋊[dicyclicAction] (Multiplicative (ZMod 4)) :=
        if w = 1 then 1 else ⟨ofAdd 1, 1⟩
      have hz₀_ne : w ≠ 1 → z₀ ≠ 1 := fun hw h ↦ by
        simp only [z₀, hw, ↓reduceIte] at h
        exact absurd (congrArg (fun u ↦ toAdd u.left) h) (by decide)
      refine ⟨{z₀}, by simp, ?_, ?_⟩
      · by_cases hw : w = 1
        · simp [z₀, hw]
        · simp [Ne.symm hw, (hz₀_ne hw).symm]
      · rw [areWeakMulFreimanIso_iff]
        refine ⟨fun _ ↦ z₀, (isWeakMulFreimanIso_iff _ _ _ _).mpr ⟨?_, fun ℓ hℓ a _ _ ↦ ?_⟩⟩
        · simp only [Finset.coe_singleton]
          refine ⟨fun _ _ ↦ rfl, fun _ hx₁ _ hx₂ _ ↦ ?_, fun _ hy ↦ ⟨w, rfl, hy.symm⟩⟩
          rw [Set.mem_singleton_iff.mp hx₁, Set.mem_singleton_iff.mp hx₂]
        · obtain rfl : ℓ = 0 := by omega
          simp

end Papers.arxiv_2407_15785
