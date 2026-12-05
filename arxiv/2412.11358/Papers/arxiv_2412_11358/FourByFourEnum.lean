module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Falvey, Heewon Hah, William
   Sheppard, Brian Sittinger, Rico Vicente, "Enumerating Diagonalizable Matrices over
   $\mathbb{Z}_{p^k}$", arXiv:2412.11358v1, https://arxiv.org/abs/2412.11358. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11358.FourByFourClassification

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Disjointness, Parameter Injectivity, and Union Classification of $4 \times 4$ Matrix Types

Pairwise disjointness, parameter injectivity, and exact union decompositions of
`MatrixType 4 p k` across all twelve canonical families (with the prime $p = 2, 3$ collapses)
for Section 7 of `arXiv:2412.11358v1` (lines 777–934 and `\label{eq:2}`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_11358

/-! ### 3. Invariants, Disjointness, Union Classification, and Collapse Witnesses -/

section ClassificationAndCollapses

private theorem pVal_symm {p k : ℕ} [Fact p.Prime] (x y : ZMod (p ^ k)) :
    pVal p k (x - y) = pVal p k (y - x) := by rw [← neg_sub y x, pVal_neg]

private theorem pVal_prime_pow {p k l : ℕ} [Fact p.Prime] (hl : l < k) :
    pVal p k ((p : ZMod (p ^ k)) ^ l) = l :=
  pVal_zmod_eq_of_val hl (by
    rw [← Nat.cast_pow, one_mul]
    exact ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hl))
    (Fact.out : p.Prime).not_dvd_one

private theorem pVal_mul_prime_pow {p k c l : ℕ} [Fact p.Prime]
    (hc0 : 1 ≤ c) (hcp : c < p) (hl : l < k) :
    pVal p k ((c : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ l) = l :=
  pVal_zmod_eq_of_val hl (by
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_right hcp
      (pow_pos (Fact.out : p.Prime).pos l)).trans_le (by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (Fact.out : p.Prime).one_le hl)))
    (Nat.not_dvd_of_pos_of_lt hc0 hcp)

private theorem pVal_two_mul_pow {p k a : ℕ} [Fact p.Prime] (hp2 : 2 < p) (ha : a < k) :
    pVal p k ((2 : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ a) = a := by
  simpa only [Nat.cast_ofNat] using pVal_mul_prime_pow (c := 2) (by decide) hp2 ha

private theorem pVal_three_mul_pow {p k a : ℕ} [Fact p.Prime] (hp3 : 3 < p) (ha : a < k) :
    pVal p k ((3 : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ a) = a := by
  simpa only [Nat.cast_ofNat] using pVal_mul_prime_pow (c := 3) (by decide) hp3 ha

private theorem pVal_sub_of_ne {p k : ℕ} [Fact p.Prime] {x y : ZMod (p ^ k)}
    (hne : pVal p k x ≠ pVal p k y) : pVal p k (x - y) = min (pVal p k x) (pVal p k y) := by
  simpa only [zero_sub, pVal_neg] using pVal_sub_eq_min_of_ne
    (show pVal p k (0 - x) ≠ pVal p k (0 - y) by simpa only [zero_sub, pVal_neg] using hne)

private theorem pVal_add_of_ne {p k : ℕ} [Fact p.Prime] {x y : ZMod (p ^ k)}
    (hne : pVal p k x ≠ pVal p k y) : pVal p k (x + y) = min (pVal p k x) (pVal p k y) := by
  rw [show x + y = x - (-y) by ring, pVal_sub_of_ne (by simpa only [pVal_neg] using hne), pVal_neg]

private theorem pVal_pow_sub_pow {p k a b : ℕ} [Fact p.Prime] (hab : a < b) (hb : b < k) :
    pVal p k ((p : ZMod (p ^ k)) ^ b - (p : ZMod (p ^ k)) ^ a) = a := by
  rw [pVal_sub_of_ne (by rw [pVal_prime_pow hb, pVal_prime_pow (hab.trans hb)]; exact hab.ne'),
    pVal_prime_pow hb, pVal_prime_pow (hab.trans hb), min_eq_right hab.le]

private theorem pVal_add_pow {p k a b : ℕ} [Fact p.Prime] (hab : a < b) (hb : b < k) :
    pVal p k ((p : ZMod (p ^ k)) ^ a + (p : ZMod (p ^ k)) ^ b) = a := by
  rw [pVal_add_of_ne (by rw [pVal_prime_pow (hab.trans hb), pVal_prime_pow hb]; exact hab.ne),
    pVal_prime_pow (hab.trans hb), pVal_prime_pow hb, min_eq_left hab.le]

private theorem pVal_zsub_add_pow {p k a b : ℕ} [Fact p.Prime] (hab : a < b) (hb : b < k) :
    pVal p k ((0 : ZMod (p ^ k)) - ((p : ZMod (p ^ k)) ^ a + (p : ZMod (p ^ k)) ^ b)) = a := by
  rw [zero_sub, pVal_neg]; exact pVal_add_pow hab hb

private def offDiagPairs4 : Finset (Sym2 (Fin 4)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)}

private theorem offDiagPairs4_eq_filter :
    offDiagPairs4 = Finset.univ.filter fun e : Sym2 (Fin 4) ↦ ¬ e.IsDiag := by
  decide

private theorem offDiagPairs4_val :
    offDiagPairs4.val =
      (s(0, 1) ::ₘ s(0, 2) ::ₘ s(0, 3) ::ₘ s(1, 2) ::ₘ s(1, 3) ::ₘ s(2, 3) ::ₘ 0) := by
  decide

private def pairPValMultiset (p k : ℕ) [Fact p.Prime] (d : Fin 4 → ZMod (p ^ k)) :
    Multiset ℕ :=
  offDiagPairs4.val.map
    (Sym2.lift ⟨fun u v ↦ pVal p k (d u - d v), fun u v ↦ pVal_symm (d u) (d v)⟩)

private theorem pairPValMultiset_eval (p k : ℕ) [Fact p.Prime] (d : Fin 4 → ZMod (p ^ k)) :
    pairPValMultiset p k d =
      {pVal p k (d 0 - d 1), pVal p k (d 0 - d 2), pVal p k (d 0 - d 3),
       pVal p k (d 1 - d 2), pVal p k (d 1 - d 3), pVal p k (d 2 - d 3)} := by
  rw [pairPValMultiset, offDiagPairs4_val]; rfl

private theorem pairPValMultiset_eq_of_hasSameType {p k : ℕ} [Fact p.Prime]
    {d₁ d₂ : Fin 4 → ZMod (p ^ k)} (hs : HasSameType 4 p k (diagSym d₁) (diagSym d₂)) :
    pairPValMultiset p k d₁ = pairPValMultiset p k d₂ := by
  classical
  obtain ⟨e, hcnt, hval⟩ := hasSameType_iff.mp hs
  let S₁ := (diagSym d₁ : Multiset (ZMod (p ^ k))).toFinset
  let S₂ := (diagSym d₂ : Multiset (ZMod (p ^ k))).toFinset
  have hfib_card : ∀ x : S₁,
      Fintype.card {u : Fin 4 // d₁ u = x.1} = Fintype.card {v : Fin 4 // d₂ v = (e x).1} := by
    intro x
    have hc := hcnt x
    have hcnt_card : ∀ (d : Fin 4 → ZMod (p ^ k)) (y : ZMod (p ^ k)),
        Multiset.count y (diagSym d : Multiset (ZMod (p ^ k))) =
          Fintype.card {u : Fin 4 // d u = y} := fun d y ↦ by
      rw [diagSym_coe, Multiset.count_map, ← Finset.filter_val, Finset.card_val,
        Fintype.card_subtype]
      simp only [eq_comm]
    rw [← hcnt_card d₁ x.1, ← hcnt_card d₂ (e x).1]
    exact hc.symm
  let φ : ∀ x : S₁, {u : Fin 4 // d₁ u = x.1} ≃ {v : Fin 4 // d₂ v = (e x).1} :=
    fun x ↦ Fintype.equivOfCardEq (hfib_card x)
  let f₁ : Fin 4 → S₁ := fun u ↦ ⟨d₁ u, by
    rw [Multiset.mem_toFinset, diagSym_coe]
    exact Multiset.mem_map_of_mem d₁ (Finset.mem_val.mpr (Finset.mem_univ u))⟩
  let f₂ : Fin 4 → S₂ := fun v ↦ ⟨d₂ v, by
    rw [Multiset.mem_toFinset, diagSym_coe]
    exact Multiset.mem_map_of_mem d₂ (Finset.mem_val.mpr (Finset.mem_univ v))⟩
  have hf1_sub : ∀ x : S₁, {u : Fin 4 // f₁ u = x} ≃ {u : Fin 4 // d₁ u = x.1} :=
    fun x ↦ Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff
  have hf2_sub : ∀ y : S₂, {v : Fin 4 // f₂ v = y} ≃ {v : Fin 4 // d₂ v = y.1} :=
    fun y ↦ Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff
  let step1 : (Σ x : S₁, {u : Fin 4 // f₁ u = x}) ≃ (Σ x : S₁, {v : Fin 4 // d₂ v = (e x).1}) :=
    Equiv.sigmaCongrRight fun x ↦ (hf1_sub x).trans (φ x)
  let step2 : (Σ x : S₁, {v : Fin 4 // d₂ v = (e x).1}) ≃
      (Σ y : S₂, {v : Fin 4 // d₂ v = y.1}) :=
    Equiv.sigmaCongrLeft (β := fun y : S₂ ↦ {v : Fin 4 // d₂ v = y.1}) e
  let step3 : (Σ y : S₂, {v : Fin 4 // d₂ v = y.1}) ≃ (Σ y : S₂, {v : Fin 4 // f₂ v = y}) :=
    Equiv.sigmaCongrRight fun y ↦ (hf2_sub y).symm
  let σ : Equiv.Perm (Fin 4) :=
    ((Equiv.sigmaFiberEquiv f₁).symm.trans step1).trans
      (step2.trans (step3.trans (Equiv.sigmaFiberEquiv f₂)))
  have hσ_eq : ∀ u : Fin 4, d₂ (σ u) = (e (f₁ u)).1 := fun u ↦ by
    have h1 : (Equiv.sigmaFiberEquiv f₁).symm u = ⟨f₁ u, ⟨u, rfl⟩⟩ := rfl
    have h1' : (step1 ((Equiv.sigmaFiberEquiv f₁).symm u)).1 = f₁ u := by
      rw [h1]; dsimp only [step1]; rw [Equiv.sigmaCongrRight_apply]
    have h2' : (step2 (step1 ((Equiv.sigmaFiberEquiv f₁).symm u))).1 = e (f₁ u) := by
      dsimp only [step2]; rw [Equiv.sigmaCongrLeft_apply]; exact congrArg e h1'
    have h3' : (step3 (step2 (step1 ((Equiv.sigmaFiberEquiv f₁).symm u)))).1 = e (f₁ u) := by
      dsimp only [step3]; rw [Equiv.sigmaCongrRight_apply, h2']
    have h4 : f₂ (σ u) = (step3 (step2 (step1 ((Equiv.sigmaFiberEquiv f₁).symm u)))).1 :=
      (step3 (step2 (step1 ((Equiv.sigmaFiberEquiv f₁).symm u)))).2.2
    exact congrArg Subtype.val (h4.trans h3')
  have hσ_pVal : ∀ u v : Fin 4, pVal p k (d₂ (σ u) - d₂ (σ v)) = pVal p k (d₁ u - d₁ v) := by
    intro u v; rw [hσ_eq u, hσ_eq v]
    by_cases huv : d₁ u = d₁ v
    · have hf_eq : f₁ u = f₁ v := Subtype.ext huv
      rw [hf_eq, huv, sub_self, sub_self]
    · exact hval (f₁ u) (f₁ v) (fun h ↦ huv (congrArg Subtype.val h))
  have himg : offDiagPairs4.image (Sym2.map σ) = offDiagPairs4 := by
    ext a; induction a using Sym2.ind with | _ u v =>
    rw [offDiagPairs4_eq_filter, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
    refine ⟨?_, fun huv ↦ ⟨s(σ.symm u, σ.symm v),
      fun h ↦ huv (σ.symm.injective h), by simp⟩⟩
    rintro ⟨b, hb, hmap⟩; induction b using Sym2.ind with | _ u' v' =>
    have hdiag : ¬ s(u', v').IsDiag := hb
    rw [Sym2.mk_isDiag_iff] at hdiag
    have : s(σ u', σ v') = s(u, v) := hmap
    intro heq; rw [heq, Sym2.eq_iff] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hdiag (σ.injective (h1.trans h2.symm))
  have hinj : Set.InjOn (Sym2.map σ) (offDiagPairs4 : Set (Sym2 (Fin 4))) := fun _ _ _ _ h ↦
    Sym2.map.injective σ.injective h
  have hval_map : offDiagPairs4.val = offDiagPairs4.val.map (Sym2.map σ) := by
    rw [← Finset.image_val_of_injOn hinj, himg]
  let w₁ : Sym2 (Fin 4) → ℕ :=
    Sym2.lift ⟨fun u v ↦ pVal p k (d₁ u - d₁ v), fun u v ↦ pVal_symm (d₁ u) (d₁ v)⟩
  let w₂ : Sym2 (Fin 4) → ℕ :=
    Sym2.lift ⟨fun u v ↦ pVal p k (d₂ u - d₂ v), fun u v ↦ pVal_symm (d₂ u) (d₂ v)⟩
  change offDiagPairs4.val.map w₁ = offDiagPairs4.val.map w₂
  conv_rhs => rw [hval_map, Multiset.map_map]
  congr 1; ext a; induction a using Sym2.ind with | _ u v =>
  exact (hσ_pVal u v).symm

private theorem pairPValMultiset_eq_of_typeOfSym_eq {p k : ℕ} [Fact p.Prime]
    {d₁ d₂ : Fin 4 → ZMod (p ^ k)} (h : typeOfSym (diagSym d₁) = typeOfSym (diagSym d₂)) :
    pairPValMultiset p k d₁ = pairPValMultiset p k d₂ :=
  pairPValMultiset_eq_of_hasSameType (typeOfSym_eq_iff.mp h)

private noncomputable def symPairPVal (p k : ℕ) [Fact p.Prime]
    (s : Sym (ZMod (p ^ k)) 4) : Multiset ℕ :=
  pairPValMultiset p k (exists_fun_of_sym s).choose

private theorem symPairPVal_diagSym {p k : ℕ} [Fact p.Prime] (d : Fin 4 → ZMod (p ^ k)) :
    symPairPVal p k (diagSym d) = pairPValMultiset p k d := by
  apply pairPValMultiset_eq_of_typeOfSym_eq
  rw [(exists_fun_of_sym (diagSym d)).choose_spec]

private noncomputable def typePairPVal (p k : ℕ) [Fact p.Prime] (T : MatrixType 4 p k) :
    Multiset ℕ :=
  Quotient.lift (symPairPVal p k) (fun s₁ s₂ hs ↦ by
    obtain ⟨d₁, hd₁⟩ := exists_fun_of_sym s₁
    obtain ⟨d₂, hd₂⟩ := exists_fun_of_sym s₂
    rw [← hd₁, ← hd₂, symPairPVal_diagSym, symPairPVal_diagSym]
    exact pairPValMultiset_eq_of_hasSameType (hd₁ ▸ hd₂ ▸ hs)) T

private theorem typePairPVal_diagSym {p k : ℕ} [Fact p.Prime] (d : Fin 4 → ZMod (p ^ k)) :
    typePairPVal p k (typeOfSym (diagSym d)) = pairPValMultiset p k d :=
  symPairPVal_diagSym d

private def pairSig (k : ℕ) (M : Multiset ℕ) : ℕ × Multiset ℕ := by
  classical
  exact (M.count k, (M.filter (· < k)).toFinset.val.map fun x ↦ M.count x)

private noncomputable def typeSig (p k : ℕ) [Fact p.Prime] (T : MatrixType 4 p k) :
    ℕ × Multiset ℕ :=
  pairSig k (typePairPVal p k T)

private theorem pairSig_of_zero {k : ℕ} {M : Multiset ℕ} (hck : M.count k = 6)
    (hf : (M.filter (· < k)).toFinset = ∅) : pairSig k M = (6, 0) := by
  classical
  simp [pairSig, hck, hf]

private theorem pairSig_of_one {k i c : ℕ} {M : Multiset ℕ} (hck : M.count k = c)
    (hf : (M.filter (· < k)).toFinset = {i}) : pairSig k M = (c, {M.count i}) := by
  classical
  simp [pairSig, hck, hf]

private theorem pairSig_of_two {k i j c : ℕ} {M : Multiset ℕ} (hij : i ≠ j)
    (hck : M.count k = c) (hf : (M.filter (· < k)).toFinset = {i, j}) :
    pairSig k M = (c, {M.count i, M.count j}) := by
  classical
  have hval : ({i, j} : Finset ℕ).val = i ::ₘ j ::ₘ 0 := by
    rw [Finset.insert_val_of_notMem (by simp [hij])]; rfl
  simp only [pairSig, hck, hf, hval, Multiset.map_cons, Multiset.map_zero,
    Multiset.insert_eq_cons, ← Multiset.cons_zero]

private theorem pairSig_of_three {k i j m c : ℕ} {M : Multiset ℕ}
    (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) (hck : M.count k = c)
    (hf : (M.filter (· < k)).toFinset = {i, j, m}) :
    pairSig k M = (c, {M.count i, M.count j, M.count m}) := by
  classical
  have hval : ({i, j, m} : Finset ℕ).val = i ::ₘ j ::ₘ m ::ₘ 0 := by
    rw [Finset.insert_val_of_notMem (by simp [hij, him]),
      Finset.insert_val_of_notMem (by simp [hjm])]; rfl
  simp only [pairSig, hck, hf, hval, Multiset.map_cons, Multiset.map_zero,
    Multiset.insert_eq_cons, ← Multiset.cons_zero]

private theorem pairwise_disjoint_of_tag {α β : Type*} (tag : α → β) :
    ∀ L : List (Finset α × β),
      (∀ p ∈ L, ∀ x ∈ p.1, tag x = p.2) →
      (L.map Prod.snd).Nodup →
      (L.map Prod.fst).Pairwise Disjoint
  | [] => fun _ _ ↦ List.Pairwise.nil
  | (s, b) :: L => fun htag hnd ↦ by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun t ht ↦ ?_, pairwise_disjoint_of_tag tag L
      (fun p hp ↦ htag p (List.mem_cons_of_mem _ hp)) hnd.2⟩
    obtain ⟨⟨t', b'⟩, htL, rfl⟩ := List.mem_map.mp ht
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have heq1 := htag (s, b) (List.mem_cons_self ..) x hx1
    have heq2 := htag (t', b') (List.mem_cons_of_mem _ htL) x hx2
    exact hnd.1 (List.mem_map.mpr ⟨(t', b'), htL, (heq1.symm.trans heq2).symm⟩)

private theorem card_foldr_union {α : Type*} [DecidableEq α] :
    ∀ L : List (Finset α), L.Pairwise Disjoint →
      (L.foldr (· ∪ ·) (∅ : Finset α)).card = (L.map Finset.card).sum
  | [] => fun _ ↦ by simp
  | s :: L => fun h ↦ by
    rw [List.pairwise_cons] at h
    have hdisj : Disjoint s (L.foldr (· ∪ ·) (∅ : Finset α)) := by
      rw [Finset.disjoint_right]; intro x hx hxs
      have hmem : ∃ t ∈ L, x ∈ t := by
        clear h hxs; induction L with
        | nil => simp at hx
        | cons t L' ih =>
          rw [List.foldr_cons, Finset.mem_union] at hx
          rcases hx with ht | hL'
          · exact ⟨t, List.mem_cons_self .., ht⟩
          · obtain ⟨t', ht', hx'⟩ := ih hL'; exact ⟨t', List.mem_cons_of_mem _ ht', hx'⟩
      obtain ⟨t, ht, hxt⟩ := hmem
      exact Finset.disjoint_left.mp (h.1 t ht) hxs hxt
    rw [List.foldr_cons, Finset.card_union_of_disjoint hdisj, List.map_cons, List.sum_cons,
      card_foldr_union L h.2]

private theorem sum_foldr_union {α : Type*} [DecidableEq α] (f : α → ℚ) :
    ∀ L : List (Finset α), L.Pairwise Disjoint →
      ∑ x ∈ L.foldr (· ∪ ·) (∅ : Finset α), f x = (L.map fun s ↦ ∑ x ∈ s, f x).sum
  | [] => fun _ ↦ by simp
  | s :: L => fun h ↦ by
    rw [List.pairwise_cons] at h
    have hdisj : Disjoint s (L.foldr (· ∪ ·) (∅ : Finset α)) := by
      rw [Finset.disjoint_right]; intro x hx hxs
      have hmem : ∃ t ∈ L, x ∈ t := by
        clear h hxs; induction L with
        | nil => simp at hx
        | cons t L' ih =>
          rw [List.foldr_cons, Finset.mem_union] at hx
          rcases hx with ht | hL'
          · exact ⟨t, List.mem_cons_self .., ht⟩
          · obtain ⟨t', ht', hx'⟩ := ih hL'; exact ⟨t', List.mem_cons_of_mem _ ht', hx'⟩
      obtain ⟨t, ht, hxt⟩ := hmem
      exact Finset.disjoint_left.mp (h.1 t ht) hxs hxt
    rw [List.foldr_cons, Finset.sum_union hdisj, List.map_cons, List.sum_cons,
      sum_foldr_union f L h.2]

private theorem pairPVal_scalar (p k : ℕ) [Fact p.Prime] :
    typePairPVal p k (typeFourScalar p k) = {k, k, k, k, k, k} := by
  rw [typeFourScalar_def, typePairPVal_diagSym, pairPValMultiset_eval]; simp

private theorem pairPVal_threeOne {p k i : ℕ} [Fact p.Prime] (hi : i < k) :
    typePairPVal p k (typeFourThreeOne p k i) = {k, k, k, i, i, i} := by
  rw [typeFourThreeOne_def, typePairPVal_diagSym, pairPValMultiset_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_self, pVal_zero, zero_sub, pVal_neg, pVal_prime_pow hi,
    Multiset.insert_eq_cons, ← Multiset.cons_zero]
  exact congrArg (k ::ₘ k ::ₘ ·) (Multiset.cons_swap i k _)

private theorem pairPVal_twoTwo {p k i : ℕ} [Fact p.Prime] (hi : i < k) :
    typePairPVal p k (typeFourTwoTwo p k i) = {k, k, i, i, i, i} := by
  rw [typeFourTwoTwo_def, typePairPVal_diagSym, pairPValMultiset_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_self, pVal_zero, zero_sub, pVal_neg, pVal_prime_pow hi,
    Multiset.insert_eq_cons, ← Multiset.cons_zero]
  rw [Multiset.cons_swap i k _, Multiset.cons_swap i k _, Multiset.cons_swap i k _]
  exact congrArg (k ::ₘ ·) (Multiset.cons_swap i k _)

private theorem pairPVal_gOne {p k i : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hi : i < k) :
    typePairPVal p k (typeFourGOne p k i) = {k, i, i, i, i, i} := by
  rw [typeFourGOne_def, typePairPVal_diagSym, pairPValMultiset_eval]
  have h2 : pVal p k ((0 : ZMod (p ^ k)) - 2 * (p : ZMod (p ^ k)) ^ i) = i := by
    rw [zero_sub, pVal_neg]; exact pVal_two_mul_pow hp2 hi
  have h3 : pVal p k ((p : ZMod (p ^ k)) ^ i - 2 * (p : ZMod (p ^ k)) ^ i) = i := by
    rw [show (p : ZMod (p ^ k)) ^ i - 2 * (p : ZMod (p ^ k)) ^ i =
      -((p : ZMod (p ^ k)) ^ i) by ring, pVal_neg]; exact pVal_prime_pow hi
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h2, h3]
  simp only [sub_self, pVal_zero, zero_sub, pVal_neg, pVal_prime_pow hi]

private theorem pairPVal_gTwo {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k) :
    typePairPVal p k (typeFourGTwo p k i j) = {k, j, j, i, i, i} := by
  rw [typeFourGTwo_def, typePairPVal_diagSym, pairPValMultiset_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_self, pVal_zero, zero_sub, pVal_neg, pVal_prime_pow hj,
    pVal_prime_pow (hij.trans hj), pVal_pow_sub_pow hij hj,
    Multiset.insert_eq_cons, ← Multiset.cons_zero]
  exact congrArg (k ::ₘ j ::ₘ ·) (Multiset.cons_swap i j _)

private theorem pairPVal_gThree {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k) :
    typePairPVal p k (typeFourGThree p k i j) = {k, j, i, i, i, i} := by
  rw [typeFourGThree_def, typePairPVal_diagSym, pairPValMultiset_eval]
  have h2 := pVal_zsub_add_pow (p := p) hij hj
  have h3 : pVal p k ((p : ZMod (p ^ k)) ^ i - ((p : ZMod (p ^ k)) ^ i +
      (p : ZMod (p ^ k)) ^ j)) = j := by
    rw [show (p : ZMod (p ^ k)) ^ i - ((p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j) =
      -((p : ZMod (p ^ k)) ^ j) by ring, pVal_neg]; exact pVal_prime_pow hj
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h2, h3]
  simp only [sub_self, pVal_zero, zero_sub, pVal_neg, pVal_prime_pow (hij.trans hj),
    Multiset.insert_eq_cons, ← Multiset.cons_zero]
  exact congrArg (k ::ₘ ·) (by
    rw [Multiset.cons_swap i j _, Multiset.cons_swap i j _, Multiset.cons_swap i j _,
      Multiset.cons_swap i j _])

private theorem pairPVal_kOne {p k i : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hi : i < k) :
    typePairPVal p k (typeFourKOne p k i) = {i, i, i, i, i, i} := by
  have hp2 : 2 < p := by omega
  rw [typeFourKOne_def, typePairPVal_diagSym, pairPValMultiset_eval]
  have h2 : pVal p k ((0 : ZMod (p ^ k)) - 2 * (p : ZMod (p ^ k)) ^ i) = i := by
    rw [zero_sub, pVal_neg]; exact pVal_two_mul_pow hp2 hi
  have h3 : pVal p k ((0 : ZMod (p ^ k)) - 3 * (p : ZMod (p ^ k)) ^ i) = i := by
    rw [zero_sub, pVal_neg]; exact pVal_three_mul_pow hp3 hi
  have h4 : pVal p k ((p : ZMod (p ^ k)) ^ i - 2 * (p : ZMod (p ^ k)) ^ i) = i := by
    rw [show (p : ZMod (p ^ k)) ^ i - 2 * (p : ZMod (p ^ k)) ^ i =
      -((p : ZMod (p ^ k)) ^ i) by ring, pVal_neg]; exact pVal_prime_pow hi
  have h5 : pVal p k ((p : ZMod (p ^ k)) ^ i - 3 * (p : ZMod (p ^ k)) ^ i) = i := by
    rw [show (p : ZMod (p ^ k)) ^ i - 3 * (p : ZMod (p ^ k)) ^ i =
      -(2 * (p : ZMod (p ^ k)) ^ i) by ring, pVal_neg]; exact pVal_two_mul_pow hp2 hi
  have h6 : pVal p k (2 * (p : ZMod (p ^ k)) ^ i - 3 * (p : ZMod (p ^ k)) ^ i) = i := by
    rw [show 2 * (p : ZMod (p ^ k)) ^ i - 3 * (p : ZMod (p ^ k)) ^ i =
      -((p : ZMod (p ^ k)) ^ i) by ring, pVal_neg]; exact pVal_prime_pow hi
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h2, h3, h4, h5, h6]
  simp only [zero_sub, pVal_neg, pVal_prime_pow hi]

private theorem pairPVal_kTwo {p k i j : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hij : i < j)
    (hj : j < k) : typePairPVal p k (typeFourKTwo p k i j) = {j, j, j, i, i, i} := by
  rw [typeFourKTwo_def, typePairPVal_diagSym, pairPValMultiset_eval]
  have h02 : pVal p k ((0 : ZMod (p ^ k)) - 2 * (p : ZMod (p ^ k)) ^ j) = j := by
    rw [zero_sub, pVal_neg]; exact pVal_two_mul_pow hp2 hj
  have h12 : pVal p k ((p : ZMod (p ^ k)) ^ j - 2 * (p : ZMod (p ^ k)) ^ j) = j := by
    rw [show (p : ZMod (p ^ k)) ^ j - 2 * (p : ZMod (p ^ k)) ^ j =
      -((p : ZMod (p ^ k)) ^ j) by ring, pVal_neg]; exact pVal_prime_pow hj
  have h23 : pVal p k (2 * (p : ZMod (p ^ k)) ^ j - (p : ZMod (p ^ k)) ^ i) = i := by
    rw [pVal_sub_of_ne (by
        rw [pVal_two_mul_pow hp2 hj, pVal_prime_pow (hij.trans hj)]; exact hij.ne'),
      pVal_two_mul_pow hp2 hj, pVal_prime_pow (hij.trans hj), min_eq_right hij.le]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h02, h12, h23]
  simp only [zero_sub, pVal_neg, pVal_prime_pow hj, pVal_prime_pow (hij.trans hj),
    pVal_pow_sub_pow hij hj, Multiset.insert_eq_cons, ← Multiset.cons_zero]
  exact congrArg (j ::ₘ j ::ₘ ·) (Multiset.cons_swap i j _)

private theorem pairPVal_kThree {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k) :
    typePairPVal p k (typeFourKThree p k i j) = {j, j, i, i, i, i} := by
  rw [typeFourKThree_def, typePairPVal_diagSym, pairPValMultiset_eval]
  have h03 := pVal_zsub_add_pow (p := p) hij hj
  have h13 : pVal p k ((p : ZMod (p ^ k)) ^ j - ((p : ZMod (p ^ k)) ^ i +
      (p : ZMod (p ^ k)) ^ j)) = i := by
    rw [show (p : ZMod (p ^ k)) ^ j - ((p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j) =
      -((p : ZMod (p ^ k)) ^ i) by ring, pVal_neg]; exact pVal_prime_pow (hij.trans hj)
  have h23 : pVal p k ((p : ZMod (p ^ k)) ^ i - ((p : ZMod (p ^ k)) ^ i +
      (p : ZMod (p ^ k)) ^ j)) = j := by
    rw [show (p : ZMod (p ^ k)) ^ i - ((p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j) =
      -((p : ZMod (p ^ k)) ^ j) by ring, pVal_neg]; exact pVal_prime_pow hj
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h03, h13, h23]
  simp only [zero_sub, pVal_neg, pVal_prime_pow hj, pVal_prime_pow (hij.trans hj),
    pVal_pow_sub_pow hij hj, Multiset.insert_eq_cons, ← Multiset.cons_zero]
  exact congrArg (j ::ₘ ·) (by
    rw [Multiset.cons_swap i j _, Multiset.cons_swap i j _, Multiset.cons_swap i j _,
      Multiset.cons_swap i j _])

private theorem pairPVal_kFour {p k i j : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hij : i < j)
    (hj : j < k) : typePairPVal p k (typeFourKFour p k i j) = {j, i, i, i, i, i} := by
  rw [typeFourKFour_def, typePairPVal_diagSym, pairPValMultiset_eval]
  have h03 : pVal p k ((0 : ZMod (p ^ k)) - 2 * (p : ZMod (p ^ k)) ^ i) = i := by
    rw [zero_sub, pVal_neg]; exact pVal_two_mul_pow hp2 (hij.trans hj)
  have h13 : pVal p k ((p : ZMod (p ^ k)) ^ j - 2 * (p : ZMod (p ^ k)) ^ i) = i := by
    rw [pVal_sub_of_ne (by
        rw [pVal_prime_pow hj, pVal_two_mul_pow hp2 (hij.trans hj)]; exact hij.ne'),
      pVal_prime_pow hj, pVal_two_mul_pow hp2 (hij.trans hj), min_eq_right hij.le]
  have h23 : pVal p k ((p : ZMod (p ^ k)) ^ i - 2 * (p : ZMod (p ^ k)) ^ i) = i := by
    rw [show (p : ZMod (p ^ k)) ^ i - 2 * (p : ZMod (p ^ k)) ^ i =
      -((p : ZMod (p ^ k)) ^ i) by ring, pVal_neg]; exact pVal_prime_pow (hij.trans hj)
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h03, h13, h23]
  simp only [zero_sub, pVal_neg, pVal_prime_pow hj, pVal_prime_pow (hij.trans hj),
    pVal_pow_sub_pow hij hj]

private theorem pairPVal_kFive {p k i j m : ℕ} [Fact p.Prime] (hij : i < j) (hjm : j < m)
    (hm : m < k) : typePairPVal p k (typeFourKFive p k i j m) = {m, j, j, i, i, i} := by
  rw [typeFourKFive_def, typePairPVal_diagSym, pairPValMultiset_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_sub, pVal_neg, pVal_prime_pow hm, pVal_prime_pow (hjm.trans hm),
    pVal_prime_pow (hij.trans (hjm.trans hm)), pVal_pow_sub_pow hjm hm,
    pVal_pow_sub_pow (hij.trans hjm) hm, pVal_pow_sub_pow hij (hjm.trans hm),
    Multiset.insert_eq_cons, ← Multiset.cons_zero]
  exact congrArg (m ::ₘ j ::ₘ ·) (Multiset.cons_swap i j _)

private theorem pairPVal_kSix {p k i j m : ℕ} [Fact p.Prime] (hij : i < j) (hjm : j < m)
    (hm : m < k) : typePairPVal p k (typeFourKSix p k i j m) = {m, j, i, i, i, i} := by
  rw [typeFourKSix_def, typePairPVal_diagSym, pairPValMultiset_eval]
  have h03 := pVal_zsub_add_pow (p := p) hij (hjm.trans hm)
  have h13 : pVal p k ((p : ZMod (p ^ k)) ^ m - ((p : ZMod (p ^ k)) ^ i +
      (p : ZMod (p ^ k)) ^ j)) = i := by
    rw [pVal_sub_of_ne (by
        rw [pVal_prime_pow hm, pVal_add_pow hij (hjm.trans hm)]; exact (hij.trans hjm).ne'),
      pVal_prime_pow hm, pVal_add_pow hij (hjm.trans hm), min_eq_right (hij.trans hjm).le]
  have h23 : pVal p k ((p : ZMod (p ^ k)) ^ i - ((p : ZMod (p ^ k)) ^ i +
      (p : ZMod (p ^ k)) ^ j)) = j := by
    rw [show (p : ZMod (p ^ k)) ^ i - ((p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j) =
      -((p : ZMod (p ^ k)) ^ j) by ring, pVal_neg]; exact pVal_prime_pow (hjm.trans hm)
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h03, h13, h23]
  simp only [zero_sub, pVal_neg, pVal_prime_pow hm, pVal_prime_pow (hij.trans (hjm.trans hm)),
    pVal_pow_sub_pow (hij.trans hjm) hm, Multiset.insert_eq_cons, ← Multiset.cons_zero]
  exact congrArg (m ::ₘ ·) (by
    rw [Multiset.cons_swap i j _, Multiset.cons_swap i j _, Multiset.cons_swap i j _,
      Multiset.cons_swap i j _])

private theorem toFinset_filter_lt_singleton {k i : ℕ} (hi : i < k) (M : Multiset ℕ)
    (hmem : ∀ x, x ∈ M → x = k ∨ x = i) (himem : i ∈ M) :
    (M.filter (· < k)).toFinset = {i} := by
  ext x
  simp only [Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hlt⟩
    rcases hmem x hx with rfl | rfl
    · omega
    · rfl
  · rintro rfl; exact ⟨himem, hi⟩

private theorem toFinset_filter_lt_singleton6 {k i a b c d e f : ℕ} (hi : i < k)
    (ha : a = k ∨ a = i) (hb : b = k ∨ b = i) (hc : c = k ∨ c = i)
    (hd : d = k ∨ d = i) (he : e = k ∨ e = i) (hf : f = k ∨ f = i)
    (himem : i ∈ ({a, b, c, d, e, f} : Multiset ℕ)) :
    (({a, b, c, d, e, f} : Multiset ℕ).filter (· < k)).toFinset = {i} :=
  toFinset_filter_lt_singleton hi _ (fun x hx ↦ by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto) himem

private theorem toFinset_filter_lt_pair {k i j : ℕ} (hij : i < j) (hj : j < k) (M : Multiset ℕ)
    (hmem : ∀ x, x ∈ M → x = k ∨ x = j ∨ x = i) (hjmem : j ∈ M) (himem : i ∈ M) :
    (M.filter (· < k)).toFinset = {j, i} := by
  ext x
  simp only [Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hlt⟩
    rcases hmem x hx with rfl | rfl | rfl
    · omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hjmem, hj⟩
    · exact ⟨himem, hij.trans hj⟩

private theorem toFinset_filter_lt_pair6 {k i j a b c d e f : ℕ} (hij : i < j) (hj : j < k)
    (ha : a = k ∨ a = j ∨ a = i) (hb : b = k ∨ b = j ∨ b = i) (hc : c = k ∨ c = j ∨ c = i)
    (hd : d = k ∨ d = j ∨ d = i) (he : e = k ∨ e = j ∨ e = i) (hf : f = k ∨ f = j ∨ f = i)
    (hjmem : j ∈ ({a, b, c, d, e, f} : Multiset ℕ))
    (himem : i ∈ ({a, b, c, d, e, f} : Multiset ℕ)) :
    (({a, b, c, d, e, f} : Multiset ℕ).filter (· < k)).toFinset = {j, i} :=
  toFinset_filter_lt_pair hij hj _ (fun x hx ↦ by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto) hjmem himem

private theorem toFinset_filter_lt_triple {k i j m : ℕ} (hij : i < j) (hjm : j < m) (hm : m < k)
    (M : Multiset ℕ) (hmem : ∀ x, x ∈ M → x = m ∨ x = j ∨ x = i)
    (hmmem : m ∈ M) (hjmem : j ∈ M) (himem : i ∈ M) :
    (M.filter (· < k)).toFinset = {m, j, i} := by
  ext x
  simp only [Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, _⟩
    rcases hmem x hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨hmmem, hm⟩
    · exact ⟨hjmem, hjm.trans hm⟩
    · exact ⟨himem, hij.trans (hjm.trans hm)⟩

private theorem typeSig_scalar (p k : ℕ) [Fact p.Prime] :
    typeSig p k (typeFourScalar p k) = (6, 0) := by
  rw [typeSig, pairPVal_scalar]
  refine pairSig_of_zero (by simp) (by ext x; simp; omega)

private theorem typeSig_threeOne {p k i : ℕ} [Fact p.Prime] (hi : i < k) :
    typeSig p k (typeFourThreeOne p k i) = (3, {3}) := by
  rw [typeSig, pairPVal_threeOne hi]
  have hcntk : Multiset.count k ({k, k, k, i, i, i} : Multiset ℕ) = 3 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hi.ne']
  have hcnti : Multiset.count i ({k, k, k, i, i, i} : Multiset ℕ) = 3 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hi.ne]
  have hfin : (({k, k, k, i, i, i} : Multiset ℕ).filter (· < k)).toFinset = {i} :=
    toFinset_filter_lt_singleton6 hi (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
      (by tauto) (by simp)
  rw [pairSig_of_one hcntk hfin, hcnti]

private theorem typeSig_twoTwo {p k i : ℕ} [Fact p.Prime] (hi : i < k) :
    typeSig p k (typeFourTwoTwo p k i) = (2, {4}) := by
  rw [typeSig, pairPVal_twoTwo hi]
  have hcntk : Multiset.count k ({k, k, i, i, i, i} : Multiset ℕ) = 2 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hi.ne']
  have hcnti : Multiset.count i ({k, k, i, i, i, i} : Multiset ℕ) = 4 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hi.ne]
  have hfin : (({k, k, i, i, i, i} : Multiset ℕ).filter (· < k)).toFinset = {i} :=
    toFinset_filter_lt_singleton6 hi (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
      (by tauto) (by simp)
  rw [pairSig_of_one hcntk hfin, hcnti]

private theorem typeSig_gOne {p k i : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hi : i < k) :
    typeSig p k (typeFourGOne p k i) = (1, {5}) := by
  rw [typeSig, pairPVal_gOne hp2 hi]
  have hcntk : Multiset.count k ({k, i, i, i, i, i} : Multiset ℕ) = 1 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hi.ne']
  have hcnti : Multiset.count i ({k, i, i, i, i, i} : Multiset ℕ) = 5 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hi.ne]
  have hfin : (({k, i, i, i, i, i} : Multiset ℕ).filter (· < k)).toFinset = {i} :=
    toFinset_filter_lt_singleton6 hi (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
      (by tauto) (by simp)
  rw [pairSig_of_one hcntk hfin, hcnti]

private theorem typeSig_gThree {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k) :
    typeSig p k (typeFourGThree p k i j) = (1, {1, 4}) := by
  rw [typeSig, pairPVal_gThree hij hj]
  have hcntk : Multiset.count k ({k, j, i, i, i, i} : Multiset ℕ) = 1 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hj.ne', (hij.trans hj).ne']
  have hcntj : Multiset.count j ({k, j, i, i, i, i} : Multiset ℕ) = 1 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hj.ne, hij.ne']
  have hcnti : Multiset.count i ({k, j, i, i, i, i} : Multiset ℕ) = 4 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, (hij.trans hj).ne, hij.ne]
  have hfin : (({k, j, i, i, i, i} : Multiset ℕ).filter (· < k)).toFinset = {j, i} :=
    toFinset_filter_lt_pair6 hij hj (by tauto) (by tauto) (by tauto) (by tauto)
      (by tauto) (by tauto) (by simp) (by simp)
  rw [pairSig_of_two hij.ne' hcntk hfin, hcntj, hcnti]

private theorem typeSig_gTwo {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k) :
    typeSig p k (typeFourGTwo p k i j) = (1, {2, 3}) := by
  rw [typeSig, pairPVal_gTwo hij hj]
  have hcntk : Multiset.count k ({k, j, j, i, i, i} : Multiset ℕ) = 1 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hj.ne', (hij.trans hj).ne']
  have hcntj : Multiset.count j ({k, j, j, i, i, i} : Multiset ℕ) = 2 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hj.ne, hij.ne']
  have hcnti : Multiset.count i ({k, j, j, i, i, i} : Multiset ℕ) = 3 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, (hij.trans hj).ne, hij.ne]
  have hfin : (({k, j, j, i, i, i} : Multiset ℕ).filter (· < k)).toFinset = {j, i} :=
    toFinset_filter_lt_pair6 hij hj (by tauto) (by tauto) (by tauto) (by tauto)
      (by tauto) (by tauto) (by simp) (by simp)
  rw [pairSig_of_two hij.ne' hcntk hfin, hcntj, hcnti]

private theorem typeSig_kOne {p k i : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hi : i < k) :
    typeSig p k (typeFourKOne p k i) = (0, {6}) := by
  rw [typeSig, pairPVal_kOne hp3 hi]
  have hcntk : Multiset.count k ({i, i, i, i, i, i} : Multiset ℕ) = 0 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hi.ne']
  have hcnti : Multiset.count i ({i, i, i, i, i, i} : Multiset ℕ) = 6 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero]
  have hfin : (({i, i, i, i, i, i} : Multiset ℕ).filter (· < k)).toFinset = {i} :=
    toFinset_filter_lt_singleton6 hi (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
      (by tauto) (by simp)
  rw [pairSig_of_one hcntk hfin, hcnti]

private theorem typeSig_kFour {p k i j : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hij : i < j)
    (hj : j < k) : typeSig p k (typeFourKFour p k i j) = (0, {1, 5}) := by
  rw [typeSig, pairPVal_kFour hp2 hij hj]
  have hcntk : Multiset.count k ({j, i, i, i, i, i} : Multiset ℕ) = 0 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hj.ne', (hij.trans hj).ne']
  have hcntj : Multiset.count j ({j, i, i, i, i, i} : Multiset ℕ) = 1 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hij.ne']
  have hcnti : Multiset.count i ({j, i, i, i, i, i} : Multiset ℕ) = 5 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hij.ne]
  have hfin : (({j, i, i, i, i, i} : Multiset ℕ).filter (· < k)).toFinset = {j, i} :=
    toFinset_filter_lt_pair6 hij hj (by tauto) (by tauto) (by tauto) (by tauto)
      (by tauto) (by tauto) (by simp) (by simp)
  rw [pairSig_of_two hij.ne' hcntk hfin, hcntj, hcnti]

private theorem typeSig_kThree {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k) :
    typeSig p k (typeFourKThree p k i j) = (0, {2, 4}) := by
  rw [typeSig, pairPVal_kThree hij hj]
  have hcntk : Multiset.count k ({j, j, i, i, i, i} : Multiset ℕ) = 0 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hj.ne', (hij.trans hj).ne']
  have hcntj : Multiset.count j ({j, j, i, i, i, i} : Multiset ℕ) = 2 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hij.ne']
  have hcnti : Multiset.count i ({j, j, i, i, i, i} : Multiset ℕ) = 4 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hij.ne]
  have hfin : (({j, j, i, i, i, i} : Multiset ℕ).filter (· < k)).toFinset = {j, i} :=
    toFinset_filter_lt_pair6 hij hj (by tauto) (by tauto) (by tauto) (by tauto)
      (by tauto) (by tauto) (by simp) (by simp)
  rw [pairSig_of_two hij.ne' hcntk hfin, hcntj, hcnti]

private theorem typeSig_kTwo {p k i j : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hij : i < j)
    (hj : j < k) : typeSig p k (typeFourKTwo p k i j) = (0, {3, 3}) := by
  rw [typeSig, pairPVal_kTwo hp2 hij hj]
  have hcntk : Multiset.count k ({j, j, j, i, i, i} : Multiset ℕ) = 0 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hj.ne', (hij.trans hj).ne']
  have hcntj : Multiset.count j ({j, j, j, i, i, i} : Multiset ℕ) = 3 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hij.ne']
  have hcnti : Multiset.count i ({j, j, j, i, i, i} : Multiset ℕ) = 3 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hij.ne]
  have hfin : (({j, j, j, i, i, i} : Multiset ℕ).filter (· < k)).toFinset = {j, i} :=
    toFinset_filter_lt_pair6 hij hj (by tauto) (by tauto) (by tauto) (by tauto)
      (by tauto) (by tauto) (by simp) (by simp)
  rw [pairSig_of_two hij.ne' hcntk hfin, hcntj, hcnti]

private theorem typeSig_kSix {p k i j m : ℕ} [Fact p.Prime] (hij : i < j) (hjm : j < m)
    (hm : m < k) : typeSig p k (typeFourKSix p k i j m) = (0, {1, 1, 4}) := by
  rw [typeSig, pairPVal_kSix hij hjm hm]
  have hcntk : Multiset.count k ({m, j, i, i, i, i} : Multiset ℕ) = 0 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hm.ne', (hjm.trans hm).ne',
      (hij.trans (hjm.trans hm)).ne']
  have hcntm : Multiset.count m ({m, j, i, i, i, i} : Multiset ℕ) = 1 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hjm.ne', (hij.trans hjm).ne']
  have hcntj : Multiset.count j ({m, j, i, i, i, i} : Multiset ℕ) = 1 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hjm.ne, hij.ne']
  have hcnti : Multiset.count i ({m, j, i, i, i, i} : Multiset ℕ) = 4 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, (hij.trans hjm).ne, hij.ne]
  have hfin : (({m, j, i, i, i, i} : Multiset ℕ).filter (· < k)).toFinset = {m, j, i} :=
    toFinset_filter_lt_triple hij hjm hm _ (fun x hx ↦ by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto) (by simp) (by simp) (by simp)
  rw [pairSig_of_three hjm.ne' (hij.trans hjm).ne' hij.ne' hcntk hfin, hcntm, hcntj, hcnti]

private theorem typeSig_kFive {p k i j m : ℕ} [Fact p.Prime] (hij : i < j) (hjm : j < m)
    (hm : m < k) : typeSig p k (typeFourKFive p k i j m) = (0, {1, 2, 3}) := by
  rw [typeSig, pairPVal_kFive hij hjm hm]
  have hcntk : Multiset.count k ({m, j, j, i, i, i} : Multiset ℕ) = 0 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hm.ne', (hjm.trans hm).ne',
      (hij.trans (hjm.trans hm)).ne']
  have hcntm : Multiset.count m ({m, j, j, i, i, i} : Multiset ℕ) = 1 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hjm.ne', (hij.trans hjm).ne']
  have hcntj : Multiset.count j ({m, j, j, i, i, i} : Multiset ℕ) = 2 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, hjm.ne, hij.ne']
  have hcnti : Multiset.count i ({m, j, j, i, i, i} : Multiset ℕ) = 3 := by
    simp [Multiset.insert_eq_cons, ← Multiset.cons_zero, (hij.trans hjm).ne, hij.ne]
  have hfin : (({m, j, j, i, i, i} : Multiset ℕ).filter (· < k)).toFinset = {m, j, i} :=
    toFinset_filter_lt_triple hij hjm hm _ (fun x hx ↦ by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto) (by simp) (by simp) (by simp)
  rw [pairSig_of_three hjm.ne' (hij.trans hjm).ne' hij.ne' hcntk hfin, hcntm, hcntj, hcnti]

private theorem threeOne_inj {p k i₁ i₂ : ℕ} [Fact p.Prime] (h1 : i₁ < k) (h2 : i₂ < k)
    (heq : typeFourThreeOne p k i₁ = typeFourThreeOne p k i₂) : i₁ = i₂ := by
  have hm : typePairPVal p k (typeFourThreeOne p k i₁) =
      typePairPVal p k (typeFourThreeOne p k i₂) := congrArg (typePairPVal p k) heq
  rw [pairPVal_threeOne h1, pairPVal_threeOne h2] at hm
  have hc := congrArg (Multiset.count i₁) hm
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.count_cons,
    Multiset.count_zero, h1.ne, ↓reduceIte] at hc
  split_ifs at hc <;> omega

private theorem twoTwo_inj {p k i₁ i₂ : ℕ} [Fact p.Prime] (h1 : i₁ < k) (h2 : i₂ < k)
    (heq : typeFourTwoTwo p k i₁ = typeFourTwoTwo p k i₂) : i₁ = i₂ := by
  have hm : typePairPVal p k (typeFourTwoTwo p k i₁) =
      typePairPVal p k (typeFourTwoTwo p k i₂) := congrArg (typePairPVal p k) heq
  rw [pairPVal_twoTwo h1, pairPVal_twoTwo h2] at hm
  have hc := congrArg (Multiset.count i₁) hm
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.count_cons,
    Multiset.count_zero, h1.ne, ↓reduceIte] at hc
  split_ifs at hc <;> omega

private theorem gOne_inj {p k i₁ i₂ : ℕ} [Fact p.Prime] (hp2 : 2 < p) (h1 : i₁ < k) (h2 : i₂ < k)
    (heq : typeFourGOne p k i₁ = typeFourGOne p k i₂) : i₁ = i₂ := by
  have hm : typePairPVal p k (typeFourGOne p k i₁) =
      typePairPVal p k (typeFourGOne p k i₂) := congrArg (typePairPVal p k) heq
  rw [pairPVal_gOne hp2 h1, pairPVal_gOne hp2 h2] at hm
  have hc := congrArg (Multiset.count i₁) hm
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.count_cons,
    Multiset.count_zero, h1.ne, ↓reduceIte] at hc
  split_ifs at hc <;> omega

private theorem gTwo_inj {p k i₁ j₁ i₂ j₂ : ℕ} [Fact p.Prime] (hij1 : i₁ < j₁) (hj1 : j₁ < k)
    (hij2 : i₂ < j₂) (hj2 : j₂ < k)
    (heq : typeFourGTwo p k i₁ j₁ = typeFourGTwo p k i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hm : typePairPVal p k (typeFourGTwo p k i₁ j₁) =
      typePairPVal p k (typeFourGTwo p k i₂ j₂) := congrArg (typePairPVal p k) heq
  rw [pairPVal_gTwo hij1 hj1, pairPVal_gTwo hij2 hj2] at hm
  have hi := congrArg (Multiset.count i₁) hm
  have hj := congrArg (Multiset.count j₁) hm
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.count_cons,
    Multiset.count_zero, (hij1.trans hj1).ne, hj1.ne, hij1.ne, hij1.ne', ↓reduceIte] at hi hj
  have : i₁ = i₂ := by split_ifs at hi <;> omega
  subst this; refine ⟨rfl, by split_ifs at hj <;> omega⟩

private theorem gThree_inj {p k i₁ j₁ i₂ j₂ : ℕ} [Fact p.Prime] (hij1 : i₁ < j₁) (hj1 : j₁ < k)
    (hij2 : i₂ < j₂) (hj2 : j₂ < k)
    (heq : typeFourGThree p k i₁ j₁ = typeFourGThree p k i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hm : typePairPVal p k (typeFourGThree p k i₁ j₁) =
      typePairPVal p k (typeFourGThree p k i₂ j₂) := congrArg (typePairPVal p k) heq
  rw [pairPVal_gThree hij1 hj1, pairPVal_gThree hij2 hj2] at hm
  have hi := congrArg (Multiset.count i₁) hm
  have hj := congrArg (Multiset.count j₁) hm
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.count_cons,
    Multiset.count_zero, (hij1.trans hj1).ne, hj1.ne, hij1.ne, hij1.ne', ↓reduceIte] at hi hj
  have : i₁ = i₂ := by split_ifs at hi <;> omega
  subst this; refine ⟨rfl, by split_ifs at hj <;> omega⟩

private theorem kOne_inj {p k i₁ i₂ : ℕ} [Fact p.Prime] (hp3 : 3 < p) (h1 : i₁ < k) (h2 : i₂ < k)
    (heq : typeFourKOne p k i₁ = typeFourKOne p k i₂) : i₁ = i₂ := by
  have hm : typePairPVal p k (typeFourKOne p k i₁) =
      typePairPVal p k (typeFourKOne p k i₂) := congrArg (typePairPVal p k) heq
  rw [pairPVal_kOne hp3 h1, pairPVal_kOne hp3 h2] at hm
  have hc := congrArg (Multiset.count i₁) hm
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.count_cons,
    Multiset.count_zero, ↓reduceIte] at hc
  by_contra h; simp [h] at hc

private theorem kTwo_inj {p k i₁ j₁ i₂ j₂ : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hij1 : i₁ < j₁) (hj1 : j₁ < k) (hij2 : i₂ < j₂) (hj2 : j₂ < k)
    (heq : typeFourKTwo p k i₁ j₁ = typeFourKTwo p k i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hm : typePairPVal p k (typeFourKTwo p k i₁ j₁) =
      typePairPVal p k (typeFourKTwo p k i₂ j₂) := congrArg (typePairPVal p k) heq
  rw [pairPVal_kTwo hp2 hij1 hj1, pairPVal_kTwo hp2 hij2 hj2] at hm
  have hi : i₁ ∈ ({j₂, j₂, j₂, i₂, i₂, i₂} : Multiset ℕ) := hm ▸ by simp
  have hj : j₁ ∈ ({j₂, j₂, j₂, i₂, i₂, i₂} : Multiset ℕ) := hm ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi hj
  omega

private theorem kThree_inj {p k i₁ j₁ i₂ j₂ : ℕ} [Fact p.Prime] (hij1 : i₁ < j₁) (hj1 : j₁ < k)
    (hij2 : i₂ < j₂) (hj2 : j₂ < k)
    (heq : typeFourKThree p k i₁ j₁ = typeFourKThree p k i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hm : typePairPVal p k (typeFourKThree p k i₁ j₁) =
      typePairPVal p k (typeFourKThree p k i₂ j₂) := congrArg (typePairPVal p k) heq
  rw [pairPVal_kThree hij1 hj1, pairPVal_kThree hij2 hj2] at hm
  have hi := congrArg (Multiset.count i₁) hm
  have hj := congrArg (Multiset.count j₁) hm
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.count_cons,
    Multiset.count_zero, hij1.ne, hij1.ne', ↓reduceIte] at hi hj
  have : i₁ = i₂ := by split_ifs at hi <;> omega
  subst this; refine ⟨rfl, by split_ifs at hj <;> omega⟩

private theorem kFour_inj {p k i₁ j₁ i₂ j₂ : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hij1 : i₁ < j₁) (hj1 : j₁ < k) (hij2 : i₂ < j₂) (hj2 : j₂ < k)
    (heq : typeFourKFour p k i₁ j₁ = typeFourKFour p k i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hm : typePairPVal p k (typeFourKFour p k i₁ j₁) =
      typePairPVal p k (typeFourKFour p k i₂ j₂) := congrArg (typePairPVal p k) heq
  rw [pairPVal_kFour hp2 hij1 hj1, pairPVal_kFour hp2 hij2 hj2] at hm
  have hi := congrArg (Multiset.count i₁) hm
  have hj := congrArg (Multiset.count j₁) hm
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.count_cons,
    Multiset.count_zero, hij1.ne, hij1.ne', ↓reduceIte] at hi hj
  have : i₁ = i₂ := by split_ifs at hi <;> omega
  subst this; refine ⟨rfl, by split_ifs at hj <;> omega⟩

private theorem kFive_inj {p k i₁ j₁ m₁ i₂ j₂ m₂ : ℕ} [Fact p.Prime]
    (hij1 : i₁ < j₁) (hjm1 : j₁ < m₁) (hm1 : m₁ < k)
    (hij2 : i₂ < j₂) (hjm2 : j₂ < m₂) (hm2 : m₂ < k)
    (heq : typeFourKFive p k i₁ j₁ m₁ = typeFourKFive p k i₂ j₂ m₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ m₁ = m₂ := by
  have hm : typePairPVal p k (typeFourKFive p k i₁ j₁ m₁) =
      typePairPVal p k (typeFourKFive p k i₂ j₂ m₂) := congrArg (typePairPVal p k) heq
  rw [pairPVal_kFive hij1 hjm1 hm1, pairPVal_kFive hij2 hjm2 hm2] at hm
  have hi := congrArg (Multiset.count i₁) hm
  have hj := congrArg (Multiset.count j₁) hm
  have hmv := congrArg (Multiset.count m₁) hm
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.count_cons,
    Multiset.count_zero, hij1.ne, hij1.ne', hjm1.ne, hjm1.ne', (hij1.trans hjm1).ne,
    (hij1.trans hjm1).ne', ↓reduceIte] at hi hj hmv
  have : i₁ = i₂ := by split_ifs at hi <;> omega
  subst this
  have : j₁ = j₂ := by split_ifs at hj <;> omega
  subst this
  exact ⟨rfl, rfl, by split_ifs at hmv <;> omega⟩

private theorem kSix_inj {p k i₁ j₁ m₁ i₂ j₂ m₂ : ℕ} [Fact p.Prime]
    (hij1 : i₁ < j₁) (hjm1 : j₁ < m₁) (hm1 : m₁ < k)
    (hij2 : i₂ < j₂) (hjm2 : j₂ < m₂) (hm2 : m₂ < k)
    (heq : typeFourKSix p k i₁ j₁ m₁ = typeFourKSix p k i₂ j₂ m₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ m₁ = m₂ := by
  have hm : typePairPVal p k (typeFourKSix p k i₁ j₁ m₁) =
      typePairPVal p k (typeFourKSix p k i₂ j₂ m₂) := congrArg (typePairPVal p k) heq
  rw [pairPVal_kSix hij1 hjm1 hm1, pairPVal_kSix hij2 hjm2 hm2] at hm
  have hi := congrArg (Multiset.count i₁) hm
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.count_cons,
    Multiset.count_zero, hij1.ne, (hij1.trans hjm1).ne, ↓reduceIte] at hi
  have : i₁ = i₂ := by split_ifs at hi <;> omega
  subst this
  have hj1_mem : j₁ ∈ ({m₂, j₂, i₁, i₁, i₁, i₁} : Multiset ℕ) := hm ▸ by simp
  have hm1_mem : m₁ ∈ ({m₂, j₂, i₁, i₁, i₁, i₁} : Multiset ℕ) := hm ▸ by simp
  have hj2_mem : j₂ ∈ ({m₁, j₁, i₁, i₁, i₁, i₁} : Multiset ℕ) := hm.symm ▸ by simp
  have hm2_mem : m₂ ∈ ({m₁, j₁, i₁, i₁, i₁, i₁} : Multiset ℕ) := hm.symm ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hj1_mem hm1_mem hj2_mem hm2_mem
  omega

private theorem injOn_sigma2_of_inj {α : Type*} (k : ℕ) (f : ℕ → ℕ → α)
    (hf : ∀ {i₁ j₁ i₂ j₂}, i₁ < j₁ → j₁ < k → i₂ < j₂ → j₂ < k →
      f i₁ j₁ = f i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) :
    Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ f x.1 x.2)
      ↑((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) := by
  rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
  rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at h1 h2
  obtain ⟨rfl, rfl⟩ := hf h1.2.1 h1.2.2 h2.2.1 h2.2.2 heq; rfl

private theorem injOn_sigma3_of_inj {α : Type*} (k : ℕ) (f : ℕ → ℕ → ℕ → α)
    (hf : ∀ {i₁ j₁ m₁ i₂ j₂ m₂}, i₁ < j₁ → j₁ < m₁ → m₁ < k →
      i₂ < j₂ → j₂ < m₂ → m₂ < k →
      f i₁ j₁ m₁ = f i₂ j₂ m₂ → i₁ = i₂ ∧ j₁ = j₂ ∧ m₁ = m₂) :
    Set.InjOn (fun x : Σ _ : ℕ, Σ _ : ℕ, ℕ ↦ f x.1 x.2.1 x.2.2)
      ↑((Finset.range k).sigma fun i ↦
        (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k) := by
  rintro ⟨i₁, j₁, m₁⟩ h1 ⟨i₂, j₂, m₂⟩ h2 heq
  rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico,
    Finset.mem_Ico] at h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := hf h1.2.1.1 h1.2.2.1 h1.2.2.2 h2.2.1.1 h2.2.2.1 h2.2.2.2 heq; rfl

private theorem sigma2_mem_iff {k i j : ℕ} :
    (⟨i, j⟩ : Σ _ : ℕ, ℕ) ∈ ((Finset.range k).sigma fun a ↦ Finset.Ico (a + 1) k) ↔
      i < j ∧ j < k := by
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
  omega

private theorem sigma3_mem_iff {k i j m : ℕ} :
    (⟨i, ⟨j, m⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈
      ((Finset.range k).sigma fun a ↦ (Finset.Ico (a + 1) k).sigma fun b ↦ Finset.Ico (b + 1) k) ↔
      i < j ∧ j < m ∧ m < k := by
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
  omega

private theorem typeSig_mem_range {p k : ℕ} [Fact p.Prime] (f : ℕ → MatrixType 4 p k)
    (sig : ℕ × Multiset ℕ) (hf : ∀ {i}, i < k → typeSig p k (f i) = sig)
    {T : MatrixType 4 p k} (hT : T ∈ (Finset.range k).image f) :
    typeSig p k T = sig := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hT
  exact hf (Finset.mem_range.mp hi)

private theorem typeSig_mem_sigma2 {p k : ℕ} [Fact p.Prime] (f : ℕ → ℕ → MatrixType 4 p k)
    (sig : ℕ × Multiset ℕ) (hf : ∀ {i j}, i < j → j < k → typeSig p k (f i j) = sig)
    {T : MatrixType 4 p k}
    (hT : T ∈ ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image (fun x ↦ f x.1 x.2)) :
    typeSig p k T = sig := by
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hT
  obtain ⟨hij', hj'⟩ := sigma2_mem_iff.mp hij
  exact hf hij' hj'

private theorem typeSig_mem_sigma3 {p k : ℕ} [Fact p.Prime]
    (f : ℕ → ℕ → ℕ → MatrixType 4 p k) (sig : ℕ × Multiset ℕ)
    (hf : ∀ {i j m}, i < j → j < m → m < k → typeSig p k (f i j m) = sig)
    {T : MatrixType 4 p k}
    (hT : T ∈ ((Finset.range k).sigma fun i ↦
      (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
      (fun x ↦ f x.1 x.2.1 x.2.2)) :
    typeSig p k T = sig := by
  obtain ⟨⟨i, j, m⟩, hijm, rfl⟩ := Finset.mem_image.mp hT
  obtain ⟨hij', hjm', hm'⟩ := sigma3_mem_iff.mp hijm
  exact hf hij' hjm' hm'

private theorem injOn_range_of_inj {α : Type*} (k : ℕ) (f : ℕ → α)
    (hf : ∀ {i₁ i₂}, i₁ < k → i₂ < k → f i₁ = f i₂ → i₁ = i₂) :
    Set.InjOn f ↑(Finset.range k) := fun _ h1 _ h2 heq ↦
  hf (Finset.mem_range.mp (Finset.mem_coe.mp h1))
    (Finset.mem_range.mp (Finset.mem_coe.mp h2)) heq

/-- Pairwise disjointness and parameter injectivity across all 12 active `MatrixType 4 p k`
families for `3 < p`. -/
theorem matrixType_four_disjoint_gt_three (p k : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    List.Pairwise Disjoint
      [ {typeFourScalar p k},
        (Finset.range k).image (typeFourThreeOne p k),
        (Finset.range k).image (typeFourTwoTwo p k),
        (Finset.range k).image (typeFourGOne p k),
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          (fun x ↦ typeFourGTwo p k x.1 x.2),
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          (fun x ↦ typeFourGThree p k x.1 x.2),
        (Finset.range k).image (typeFourKOne p k),
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          (fun x ↦ typeFourKTwo p k x.1 x.2),
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          (fun x ↦ typeFourKThree p k x.1 x.2),
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          (fun x ↦ typeFourKFour p k x.1 x.2),
        ((Finset.range k).sigma fun i ↦
          (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
          (fun x ↦ typeFourKFive p k x.1 x.2.1 x.2.2),
        ((Finset.range k).sigma fun i ↦
          (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
          (fun x ↦ typeFourKSix p k x.1 x.2.1 x.2.2) ] ∧
      Set.InjOn (typeFourThreeOne p k) ↑(Finset.range k) ∧
      Set.InjOn (typeFourTwoTwo p k) ↑(Finset.range k) ∧
      Set.InjOn (typeFourGOne p k) ↑(Finset.range k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ typeFourGTwo p k x.1 x.2)
        ↑((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ typeFourGThree p k x.1 x.2)
        ↑((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) ∧
      Set.InjOn (typeFourKOne p k) ↑(Finset.range k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ typeFourKTwo p k x.1 x.2)
        ↑((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ typeFourKThree p k x.1 x.2)
        ↑((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ typeFourKFour p k x.1 x.2)
        ↑((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, Σ _ : ℕ, ℕ ↦ typeFourKFive p k x.1 x.2.1 x.2.2)
        ↑((Finset.range k).sigma fun i ↦
          (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, Σ _ : ℕ, ℕ ↦ typeFourKSix p k x.1 x.2.1 x.2.2)
        ↑((Finset.range k).sigma fun i ↦
          (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k) := by
  have hp2 : 2 < p := by omega
  let P := (Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k
  let Q := (Finset.range k).sigma fun i ↦
    (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k
  let tagged : List (Finset (MatrixType 4 p k) × (ℕ × Multiset ℕ)) :=
    [ ({typeFourScalar p k}, (6, 0)),
      ((Finset.range k).image (typeFourThreeOne p k), (3, {3})),
      ((Finset.range k).image (typeFourTwoTwo p k), (2, {4})),
      ((Finset.range k).image (typeFourGOne p k), (1, {5})),
      (P.image (fun x ↦ typeFourGTwo p k x.1 x.2), (1, {2, 3})),
      (P.image (fun x ↦ typeFourGThree p k x.1 x.2), (1, {1, 4})),
      ((Finset.range k).image (typeFourKOne p k), (0, {6})),
      (P.image (fun x ↦ typeFourKTwo p k x.1 x.2), (0, {3, 3})),
      (P.image (fun x ↦ typeFourKThree p k x.1 x.2), (0, {2, 4})),
      (P.image (fun x ↦ typeFourKFour p k x.1 x.2), (0, {1, 5})),
      (Q.image (fun x ↦ typeFourKFive p k x.1 x.2.1 x.2.2), (0, {1, 2, 3})),
      (Q.image (fun x ↦ typeFourKSix p k x.1 x.2.1 x.2.2), (0, {1, 1, 4})) ]
  have hdisj := pairwise_disjoint_of_tag (typeSig p k) tagged (fun pair hp T hT ↦ by
    simp only [tagged, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Finset.mem_singleton.mp hT]; exact typeSig_scalar p k
    · exact typeSig_mem_range _ _ typeSig_threeOne hT
    · exact typeSig_mem_range _ _ typeSig_twoTwo hT
    · exact typeSig_mem_range _ _ (typeSig_gOne hp2) hT
    · exact typeSig_mem_sigma2 _ _ typeSig_gTwo hT
    · exact typeSig_mem_sigma2 _ _ typeSig_gThree hT
    · exact typeSig_mem_range _ _ (typeSig_kOne hp3) hT
    · exact typeSig_mem_sigma2 _ _ (typeSig_kTwo hp2) hT
    · exact typeSig_mem_sigma2 _ _ typeSig_kThree hT
    · exact typeSig_mem_sigma2 _ _ (typeSig_kFour hp2) hT
    · exact typeSig_mem_sigma3 _ _ typeSig_kFive hT
    · exact typeSig_mem_sigma3 _ _ typeSig_kSix hT)
    (show ([(6, 0), (3, {3}), (2, {4}), (1, {5}), (1, {2, 3}), (1, {1, 4}), (0, {6}),
      (0, {3, 3}), (0, {2, 4}), (0, {1, 5}), (0, {1, 2, 3}),
      (0, {1, 1, 4})] : List (ℕ × Multiset ℕ)).Nodup from by decide)
  refine ⟨hdisj,
    injOn_range_of_inj k _ threeOne_inj,
    injOn_range_of_inj k _ twoTwo_inj,
    injOn_range_of_inj k _ (gOne_inj hp2),
    injOn_sigma2_of_inj k _ gTwo_inj,
    injOn_sigma2_of_inj k _ gThree_inj,
    injOn_range_of_inj k _ (kOne_inj hp3),
    injOn_sigma2_of_inj k _ (kTwo_inj hp2),
    injOn_sigma2_of_inj k _ kThree_inj,
    injOn_sigma2_of_inj k _ (kFour_inj hp2),
    injOn_sigma3_of_inj k _ kFive_inj,
    injOn_sigma3_of_inj k _ kSix_inj⟩

/-- Pairwise disjointness and parameter injectivity across all 11 active `MatrixType 4 3 k`
families (where `k4-1` is absent). -/
theorem matrixType_four_disjoint_three (k : ℕ) :
    List.Pairwise Disjoint
      [ {typeFourScalar 3 k},
        (Finset.range k).image (typeFourThreeOne 3 k),
        (Finset.range k).image (typeFourTwoTwo 3 k),
        (Finset.range k).image (typeFourGOne 3 k),
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          (fun x ↦ typeFourGTwo 3 k x.1 x.2),
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          (fun x ↦ typeFourGThree 3 k x.1 x.2),
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          (fun x ↦ typeFourKTwo 3 k x.1 x.2),
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          (fun x ↦ typeFourKThree 3 k x.1 x.2),
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          (fun x ↦ typeFourKFour 3 k x.1 x.2),
        ((Finset.range k).sigma fun i ↦
          (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
          (fun x ↦ typeFourKFive 3 k x.1 x.2.1 x.2.2),
        ((Finset.range k).sigma fun i ↦
          (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
          (fun x ↦ typeFourKSix 3 k x.1 x.2.1 x.2.2) ] ∧
      Set.InjOn (typeFourThreeOne 3 k) ↑(Finset.range k) ∧
      Set.InjOn (typeFourTwoTwo 3 k) ↑(Finset.range k) ∧
      Set.InjOn (typeFourGOne 3 k) ↑(Finset.range k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ typeFourGTwo 3 k x.1 x.2)
        ↑((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ typeFourGThree 3 k x.1 x.2)
        ↑((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ typeFourKTwo 3 k x.1 x.2)
        ↑((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ typeFourKThree 3 k x.1 x.2)
        ↑((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ typeFourKFour 3 k x.1 x.2)
        ↑((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, Σ _ : ℕ, ℕ ↦ typeFourKFive 3 k x.1 x.2.1 x.2.2)
        ↑((Finset.range k).sigma fun i ↦
          (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, Σ _ : ℕ, ℕ ↦ typeFourKSix 3 k x.1 x.2.1 x.2.2)
        ↑((Finset.range k).sigma fun i ↦
          (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P := (Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k
  let Q := (Finset.range k).sigma fun i ↦
    (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k
  let tagged : List (Finset (MatrixType 4 3 k) × (ℕ × Multiset ℕ)) :=
    [ ({typeFourScalar 3 k}, (6, 0)),
      ((Finset.range k).image (typeFourThreeOne 3 k), (3, {3})),
      ((Finset.range k).image (typeFourTwoTwo 3 k), (2, {4})),
      ((Finset.range k).image (typeFourGOne 3 k), (1, {5})),
      (P.image (fun x ↦ typeFourGTwo 3 k x.1 x.2), (1, {2, 3})),
      (P.image (fun x ↦ typeFourGThree 3 k x.1 x.2), (1, {1, 4})),
      (P.image (fun x ↦ typeFourKTwo 3 k x.1 x.2), (0, {3, 3})),
      (P.image (fun x ↦ typeFourKThree 3 k x.1 x.2), (0, {2, 4})),
      (P.image (fun x ↦ typeFourKFour 3 k x.1 x.2), (0, {1, 5})),
      (Q.image (fun x ↦ typeFourKFive 3 k x.1 x.2.1 x.2.2), (0, {1, 2, 3})),
      (Q.image (fun x ↦ typeFourKSix 3 k x.1 x.2.1 x.2.2), (0, {1, 1, 4})) ]
  have hdisj := pairwise_disjoint_of_tag (typeSig 3 k) tagged (fun pair hp T hT ↦ by
    simp only [tagged, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Finset.mem_singleton.mp hT]; exact typeSig_scalar 3 k
    · exact typeSig_mem_range _ _ typeSig_threeOne hT
    · exact typeSig_mem_range _ _ typeSig_twoTwo hT
    · exact typeSig_mem_range _ _ (typeSig_gOne (by decide)) hT
    · exact typeSig_mem_sigma2 _ _ typeSig_gTwo hT
    · exact typeSig_mem_sigma2 _ _ typeSig_gThree hT
    · exact typeSig_mem_sigma2 _ _ (typeSig_kTwo (by decide)) hT
    · exact typeSig_mem_sigma2 _ _ typeSig_kThree hT
    · exact typeSig_mem_sigma2 _ _ (typeSig_kFour (by decide)) hT
    · exact typeSig_mem_sigma3 _ _ typeSig_kFive hT
    · exact typeSig_mem_sigma3 _ _ typeSig_kSix hT)
    (show ([(6, 0), (3, {3}), (2, {4}), (1, {5}), (1, {2, 3}), (1, {1, 4}), (0, {3, 3}),
      (0, {2, 4}), (0, {1, 5}), (0, {1, 2, 3}),
      (0, {1, 1, 4})] : List (ℕ × Multiset ℕ)).Nodup from by decide)
  refine ⟨hdisj,
    injOn_range_of_inj k _ threeOne_inj,
    injOn_range_of_inj k _ twoTwo_inj,
    injOn_range_of_inj k _ (gOne_inj (by decide)),
    injOn_sigma2_of_inj k _ gTwo_inj,
    injOn_sigma2_of_inj k _ gThree_inj,
    injOn_sigma2_of_inj k _ (kTwo_inj (by decide)),
    injOn_sigma2_of_inj k _ kThree_inj,
    injOn_sigma2_of_inj k _ (kFour_inj (by decide)),
    injOn_sigma3_of_inj k _ kFive_inj,
    injOn_sigma3_of_inj k _ kSix_inj⟩

/-- Pairwise disjointness and parameter injectivity across all 8 active `MatrixType 4 2 k`
families (where `g1`, `k4-1`, `k4-2`, and `k4-4` are absent). -/
theorem matrixType_four_disjoint_two (k : ℕ) :
    List.Pairwise Disjoint
      [ {typeFourScalar 2 k},
        (Finset.range k).image (typeFourThreeOne 2 k),
        (Finset.range k).image (typeFourTwoTwo 2 k),
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          (fun x ↦ typeFourGTwo 2 k x.1 x.2),
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          (fun x ↦ typeFourGThree 2 k x.1 x.2),
        ((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
          (fun x ↦ typeFourKThree 2 k x.1 x.2),
        ((Finset.range k).sigma fun i ↦
          (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
          (fun x ↦ typeFourKFive 2 k x.1 x.2.1 x.2.2),
        ((Finset.range k).sigma fun i ↦
          (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
          (fun x ↦ typeFourKSix 2 k x.1 x.2.1 x.2.2) ] ∧
      Set.InjOn (typeFourThreeOne 2 k) ↑(Finset.range k) ∧
      Set.InjOn (typeFourTwoTwo 2 k) ↑(Finset.range k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ typeFourGTwo 2 k x.1 x.2)
        ↑((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ typeFourGThree 2 k x.1 x.2)
        ↑((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ typeFourKThree 2 k x.1 x.2)
        ↑((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, Σ _ : ℕ, ℕ ↦ typeFourKFive 2 k x.1 x.2.1 x.2.2)
        ↑((Finset.range k).sigma fun i ↦
          (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k) ∧
      Set.InjOn (fun x : Σ _ : ℕ, Σ _ : ℕ, ℕ ↦ typeFourKSix 2 k x.1 x.2.1 x.2.2)
        ↑((Finset.range k).sigma fun i ↦
          (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P := (Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k
  let Q := (Finset.range k).sigma fun i ↦
    (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k
  let tagged : List (Finset (MatrixType 4 2 k) × (ℕ × Multiset ℕ)) :=
    [ ({typeFourScalar 2 k}, (6, 0)),
      ((Finset.range k).image (typeFourThreeOne 2 k), (3, {3})),
      ((Finset.range k).image (typeFourTwoTwo 2 k), (2, {4})),
      (P.image (fun x ↦ typeFourGTwo 2 k x.1 x.2), (1, {2, 3})),
      (P.image (fun x ↦ typeFourGThree 2 k x.1 x.2), (1, {1, 4})),
      (P.image (fun x ↦ typeFourKThree 2 k x.1 x.2), (0, {2, 4})),
      (Q.image (fun x ↦ typeFourKFive 2 k x.1 x.2.1 x.2.2), (0, {1, 2, 3})),
      (Q.image (fun x ↦ typeFourKSix 2 k x.1 x.2.1 x.2.2), (0, {1, 1, 4})) ]
  have hdisj := pairwise_disjoint_of_tag (typeSig 2 k) tagged (fun pair hp T hT ↦ by
    simp only [tagged, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Finset.mem_singleton.mp hT]; exact typeSig_scalar 2 k
    · exact typeSig_mem_range _ _ typeSig_threeOne hT
    · exact typeSig_mem_range _ _ typeSig_twoTwo hT
    · exact typeSig_mem_sigma2 _ _ typeSig_gTwo hT
    · exact typeSig_mem_sigma2 _ _ typeSig_gThree hT
    · exact typeSig_mem_sigma2 _ _ typeSig_kThree hT
    · exact typeSig_mem_sigma3 _ _ typeSig_kFive hT
    · exact typeSig_mem_sigma3 _ _ typeSig_kSix hT)
    (show ([(6, 0), (3, {3}), (2, {4}), (1, {2, 3}), (1, {1, 4}), (0, {2, 4}),
      (0, {1, 2, 3}), (0, {1, 1, 4})] : List (ℕ × Multiset ℕ)).Nodup from by decide)
  refine ⟨hdisj,
    injOn_range_of_inj k _ threeOne_inj,
    injOn_range_of_inj k _ twoTwo_inj,
    injOn_sigma2_of_inj k _ gTwo_inj,
    injOn_sigma2_of_inj k _ gThree_inj,
    injOn_sigma2_of_inj k _ kThree_inj,
    injOn_sigma3_of_inj k _ kFive_inj,
    injOn_sigma3_of_inj k _ kSix_inj⟩

/-- Complete classification of `MatrixType 4 p k` for `3 < p` into all 12 families. -/
theorem matrixType_four_eq_union_gt_three (p k : ℕ) [Fact p.Prime] (_hp3 : 3 < p) :
    (Finset.univ : Finset (MatrixType 4 p k)) =
      insert (typeFourScalar p k)
        ((Finset.range k).image (typeFourThreeOne p k) ∪
          ((Finset.range k).image (typeFourTwoTwo p k) ∪
            ((Finset.range k).image (typeFourGOne p k) ∪
              (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                  (fun x ↦ typeFourGTwo p k x.1 x.2) ∪
                (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                    (fun x ↦ typeFourGThree p k x.1 x.2) ∪
                  ((Finset.range k).image (typeFourKOne p k) ∪
                    (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                        (fun x ↦ typeFourKTwo p k x.1 x.2) ∪
                      (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                          (fun x ↦ typeFourKThree p k x.1 x.2) ∪
                        (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                            (fun x ↦ typeFourKFour p k x.1 x.2) ∪
                          (((Finset.range k).sigma fun i ↦
                            (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
                              (fun x ↦ typeFourKFive p k x.1 x.2.1 x.2.2) ∪
                            ((Finset.range k).sigma fun i ↦
                              (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
                                (fun x ↦ typeFourKSix p k x.1 x.2.1 x.2.2))))))))))) := by
  ext T
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_range, Finset.mem_sigma, Finset.mem_Ico, true_iff]
  rcases matrixType_four_cases T with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨_, i, hi, rfl⟩ |
      ⟨i, j, hij, hj, rfl⟩ | ⟨i, j, hij, hj, rfl⟩ | ⟨_, i, hi, rfl⟩ |
      ⟨_, i, j, hij, hj, rfl⟩ | ⟨i, j, hij, hj, rfl⟩ | ⟨_, i, j, hij, hj, rfl⟩ |
      ⟨i, j, m, hij, hjm, hm, rfl⟩ | ⟨i, j, m, hij, hjm, hm, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨i, j, m⟩, ⟨(hij.trans hjm).trans hm, ⟨Nat.succ_le_of_lt hij, hjm.trans hm⟩,
        Nat.succ_le_of_lt hjm, hm⟩, rfl⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨i, j, m⟩, ⟨(hij.trans hjm).trans hm, ⟨Nat.succ_le_of_lt hij, hjm.trans hm⟩,
        Nat.succ_le_of_lt hjm, hm⟩, rfl⟩))))))))))

/-- Complete classification of `MatrixType 4 3 k` into 11 families (where `k4-1` is absent). -/
theorem matrixType_four_eq_union_three (k : ℕ) :
    (Finset.univ : Finset (MatrixType 4 3 k)) =
      insert (typeFourScalar 3 k)
        ((Finset.range k).image (typeFourThreeOne 3 k) ∪
          ((Finset.range k).image (typeFourTwoTwo 3 k) ∪
            ((Finset.range k).image (typeFourGOne 3 k) ∪
              (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                  (fun x ↦ typeFourGTwo 3 k x.1 x.2) ∪
                (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                    (fun x ↦ typeFourGThree 3 k x.1 x.2) ∪
                  (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                      (fun x ↦ typeFourKTwo 3 k x.1 x.2) ∪
                    (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                        (fun x ↦ typeFourKThree 3 k x.1 x.2) ∪
                      (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                          (fun x ↦ typeFourKFour 3 k x.1 x.2) ∪
                        (((Finset.range k).sigma fun i ↦
                          (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
                            (fun x ↦ typeFourKFive 3 k x.1 x.2.1 x.2.2) ∪
                          ((Finset.range k).sigma fun i ↦
                            (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
                              (fun x ↦ typeFourKSix 3 k x.1 x.2.1 x.2.2)))))))))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  ext T
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_range, Finset.mem_sigma, Finset.mem_Ico, true_iff]
  rcases matrixType_four_cases T with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨_, i, hi, rfl⟩ |
      ⟨i, j, hij, hj, rfl⟩ | ⟨i, j, hij, hj, rfl⟩ | ⟨h3, _⟩ |
      ⟨_, i, j, hij, hj, rfl⟩ | ⟨i, j, hij, hj, rfl⟩ | ⟨_, i, j, hij, hj, rfl⟩ |
      ⟨i, j, m, hij, hjm, hm, rfl⟩ | ⟨i, j, m, hij, hjm, hm, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩)))))
  · omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨i, j, m⟩, ⟨(hij.trans hjm).trans hm, ⟨Nat.succ_le_of_lt hij, hjm.trans hm⟩,
        Nat.succ_le_of_lt hjm, hm⟩, rfl⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨i, j, m⟩, ⟨(hij.trans hjm).trans hm, ⟨Nat.succ_le_of_lt hij, hjm.trans hm⟩,
        Nat.succ_le_of_lt hjm, hm⟩, rfl⟩)))))))))

/-- Complete classification of `MatrixType 4 2 k` into 8 families (where `g1`, `k4-1`, `k4-2`, and
`k4-4` are absent). -/
theorem matrixType_four_eq_union_two (k : ℕ) :
    (Finset.univ : Finset (MatrixType 4 2 k)) =
      insert (typeFourScalar 2 k)
        ((Finset.range k).image (typeFourThreeOne 2 k) ∪
          ((Finset.range k).image (typeFourTwoTwo 2 k) ∪
            (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                (fun x ↦ typeFourGTwo 2 k x.1 x.2) ∪
              (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                  (fun x ↦ typeFourGThree 2 k x.1 x.2) ∪
                (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                    (fun x ↦ typeFourKThree 2 k x.1 x.2) ∪
                  (((Finset.range k).sigma fun i ↦
                    (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
                      (fun x ↦ typeFourKFive 2 k x.1 x.2.1 x.2.2) ∪
                    ((Finset.range k).sigma fun i ↦
                      (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
                        (fun x ↦ typeFourKSix 2 k x.1 x.2.1 x.2.2))))))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ext T
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_range, Finset.mem_sigma, Finset.mem_Ico, true_iff]
  rcases matrixType_four_cases T with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨h2, _⟩ |
      ⟨i, j, hij, hj, rfl⟩ | ⟨i, j, hij, hj, rfl⟩ | ⟨h3, _⟩ | ⟨h2, _⟩ |
      ⟨i, j, hij, hj, rfl⟩ | ⟨h2, _⟩ |
      ⟨i, j, m, hij, hjm, hm, rfl⟩ | ⟨i, j, m, hij, hjm, hm, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  · omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩))))
  · omega
  · omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨i, j⟩, ⟨hij.trans hj, hij, hj⟩, rfl⟩)))))
  · omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨i, j, m⟩, ⟨(hij.trans hjm).trans hm, ⟨Nat.succ_le_of_lt hij, hjm.trans hm⟩,
        Nat.succ_le_of_lt hjm, hm⟩, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨i, j, m⟩, ⟨(hij.trans hjm).trans hm, ⟨Nat.succ_le_of_lt hij, hjm.trans hm⟩,
        Nat.succ_le_of_lt hjm, hm⟩, rfl⟩))))))

/-- Unified classification of `MatrixType 4 p k` for every prime `p` and `k`. -/
theorem matrixType_four_eq_union (p k : ℕ) [Fact p.Prime] :
    (Finset.univ : Finset (MatrixType 4 p k)) =
      if 3 < p then
        insert (typeFourScalar p k)
          ((Finset.range k).image (typeFourThreeOne p k) ∪
            ((Finset.range k).image (typeFourTwoTwo p k) ∪
              ((Finset.range k).image (typeFourGOne p k) ∪
                (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                    (fun x ↦ typeFourGTwo p k x.1 x.2) ∪
                  (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                      (fun x ↦ typeFourGThree p k x.1 x.2) ∪
                    ((Finset.range k).image (typeFourKOne p k) ∪
                      (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                          (fun x ↦ typeFourKTwo p k x.1 x.2) ∪
                        (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                            (fun x ↦ typeFourKThree p k x.1 x.2) ∪
                          (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                              (fun x ↦ typeFourKFour p k x.1 x.2) ∪
                            (((Finset.range k).sigma fun i ↦
                              (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
                                (fun x ↦ typeFourKFive p k x.1 x.2.1 x.2.2) ∪
                              ((Finset.range k).sigma fun i ↦
                                (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
                                  (fun x ↦ typeFourKSix p k x.1 x.2.1 x.2.2)))))))))))
      else if p = 3 then
        insert (typeFourScalar p k)
          ((Finset.range k).image (typeFourThreeOne p k) ∪
            ((Finset.range k).image (typeFourTwoTwo p k) ∪
              ((Finset.range k).image (typeFourGOne p k) ∪
                (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                    (fun x ↦ typeFourGTwo p k x.1 x.2) ∪
                  (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                      (fun x ↦ typeFourGThree p k x.1 x.2) ∪
                    (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                        (fun x ↦ typeFourKTwo p k x.1 x.2) ∪
                      (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                          (fun x ↦ typeFourKThree p k x.1 x.2) ∪
                        (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                            (fun x ↦ typeFourKFour p k x.1 x.2) ∪
                          (((Finset.range k).sigma fun i ↦
                            (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
                              (fun x ↦ typeFourKFive p k x.1 x.2.1 x.2.2) ∪
                            ((Finset.range k).sigma fun i ↦
                              (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
                                (fun x ↦ typeFourKSix p k x.1 x.2.1 x.2.2))))))))))
      else
        insert (typeFourScalar p k)
          ((Finset.range k).image (typeFourThreeOne p k) ∪
            ((Finset.range k).image (typeFourTwoTwo p k) ∪
              (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                  (fun x ↦ typeFourGTwo p k x.1 x.2) ∪
                (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                    (fun x ↦ typeFourGThree p k x.1 x.2) ∪
                  (((Finset.range k).sigma fun i ↦ Finset.Ico (i + 1) k).image
                      (fun x ↦ typeFourKThree p k x.1 x.2) ∪
                    (((Finset.range k).sigma fun i ↦
                      (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
                        (fun x ↦ typeFourKFive p k x.1 x.2.1 x.2.2) ∪
                      ((Finset.range k).sigma fun i ↦
                        (Finset.Ico (i + 1) k).sigma fun j ↦ Finset.Ico (j + 1) k).image
                          (fun x ↦ typeFourKSix p k x.1 x.2.1 x.2.2))))))) := by
  by_cases hp3 : 3 < p
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp3 h)]
    exact matrixType_four_eq_union_gt_three p k hp3
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp3)]
    by_cases hp3eq : p = 3
    · subst hp3eq; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact matrixType_four_eq_union_three k
    · have hp2 : p = 2 := by have := (Fact.out : p.Prime).two_le; omega
      subst hp2; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      exact matrixType_four_eq_union_two k

end ClassificationAndCollapses

end Papers.arxiv_2412_11358
