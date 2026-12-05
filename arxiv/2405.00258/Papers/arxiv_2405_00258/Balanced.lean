module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Tuvi Etzion, Ron M.
   Roth, "On Nearly Perfect Covering Codes", arXiv:2405.00258, https://arxiv.org/abs/2405.00258,
   DOI: https://doi.org/10.1109/tit.2025.3528303. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00258.Constructions

/-!
# Balanced Nearly Perfect 1-Covering Codes and Self-Dual Sequence Doubling

Formalizes Section V (`\label{sec:balanced}`, lines 1553–1774) of Boruchovsky, Etzion, and Roth,
*On Nearly Perfect Covering Codes* (`main.tex`), under standard
Lean axioms.

## Formalization Notes

* **Typo in length of `V` (lines 1647, 1664, 1744)**: Lines 1647/1744 write "`V = (0, Z)` of
  length `2^r`" while line 1664 defines `\cE` as even-weight length-`2^{r-1}` words starting with
  `0` (matching `X + V` at lines 1626/1650). Both `X` and `V` have length `2 ^ k = 2 ^ (r - 1)`.
-/

public section
namespace Papers.arxiv_2405_00258
open InformationTheory TauCeti Finset Function Set

section Helpers
private lemma z2_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma z2_ne1 {a b : ZMod 2} : a ≠ b ↔ a + b = 1 := by revert a b; decide
private lemma z2_add0 {a b : ZMod 2} : a + b = 0 ↔ a = b := by revert a b; decide
private lemma z2_cancel {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y :=
  funext fun i ↦ by rw [Pi.add_apply, Pi.add_apply, ← add_assoc, z2_self, zero_add]
private lemma hdist_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingDist x y = hammingNorm (x + y) := by
  rw [hammingDist_eq_hammingNorm]; congr 1; ext i; simp [Pi.add_apply, Pi.neg_apply]
private lemma even_hnorm_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    Even (hammingNorm (x + y)) ↔ (Even (hammingNorm x) ↔ Even (hammingNorm y)) := by
  have := hammingNorm_add_add_two_mul_card_support_inter x y; simp only [Nat.even_iff] at *; omega
private lemma even_hdist {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    Even (hammingDist x y) ↔ (Even (hammingNorm x) ↔ Even (hammingNorm y)) := by
  rw [hdist_add, even_hnorm_add]
private lemma two_mul_add_two_le_pow {r : ℕ} (hr : 3 ≤ r) : 2 * r + 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with | base => decide | succ _ _ ih => rw [pow_succ]; omega
private lemma ne_of_card_pow {α : Type*} {S : Set α} {e : ℕ} (hS : Nat.card S = 2 ^ e) :
    S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
  rw [h, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty] at hS
  exact (pow_pos (by decide) e).ne hS
private lemma mod_shift_cancel {M a b k : ℕ} (j : Fin M) (h : a + b = M * k) :
    (b + (a + j.val) % M) % M = j.val := by
  rw [Nat.add_mod_mod, show b + (a + j.val) = M * k + j.val by omega,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.isLt]
private def shiftEquiv {M : ℕ} (hM : 0 < M) (s : ℕ) : Fin M ≃ Fin M where
  toFun j := ⟨(s + j.val) % M, Nat.mod_lt _ hM⟩
  invFun j := ⟨(M - s % M + j.val) % M, Nat.mod_lt _ hM⟩
  left_inv j := Fin.ext <| mod_shift_cancel (a := s) (b := M - s % M) (k := s / M + 1) j
    (by have := Nat.mod_lt s hM; have := Nat.div_add_mod s M; rw [mul_add, mul_one]; omega)
  right_inv j := Fin.ext <| mod_shift_cancel (a := M - s % M) (b := s) (k := s / M + 1) j
    (by have := Nat.mod_lt s hM; have := Nat.div_add_mod s M; rw [mul_add, mul_one]; omega)
private lemma mod_sub1_iff {M : ℕ} (hM : 0 < M) (s : ℕ) (j : Fin M) : (s + j.val) % M = M - 1 ↔
    j = (shiftEquiv hM s).symm ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by
  rw [Equiv.eq_symm_apply (shiftEquiv hM s), Fin.ext_iff]; rfl
end Helpers

/-! ### 1. Balanced NP1CC definition and parameter characterizations -/
section BalancedDef
variable {ι : Type*} [Fintype ι]
/-- Number of unordered Type I partner pairs `{c, c'}` in `C` disagreeing at coordinate `i`. -/
@[expose] noncomputable def typeIPairDisagreeCount (C : Set (ι → ZMod 2)) (i : ι) : ℕ :=
  Nat.card ↥{p : Finset (ι → ZMod 2) | ∃ c c', IsTypeIPair C c c' ∧ c i ≠ c' i ∧ p = {c, c'}}
theorem typeIPairDisagreeCount_def (C : Set (ι → ZMod 2)) (i : ι) : typeIPairDisagreeCount C i =
    Nat.card ↥{p : Finset (ι → ZMod 2) |
      ∃ c c', IsTypeIPair C c c' ∧ c i ≠ c' i ∧ p = {c, c'}} := rfl
/-- Double-counting formula for `typeIPairDisagreeCount` in terms of `partner C c`. -/
theorem two_mul_typeIPairDisagreeCount {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) (i : ι) :
    2 * typeIPairDisagreeCount C i = ((Set.toFinite C).toFinset.filter fun c ↦
      hammingDist c (partner C c) = 1 ∧ c i ≠ partner C c i).card := by
  classical
  let S := (Set.toFinite C).toFinset.filter fun c ↦
    hammingDist c (partner C c) = 1 ∧ c i ≠ partner C c i
  let P := S.image fun c ↦ ({c, partner C c} : Finset (ι → ZMod 2))
  have hfib : ∀ p ∈ P, (S.filter fun c ↦ ({c, partner C c} : Finset _) = p).card = 2 := by
    rintro p hp; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    have haC := (Set.toFinite C).mem_toFinset.mp (Finset.mem_filter.mp ha).1
    have hpa := partner_partner hC haC; rcases Finset.mem_filter.mp ha with ⟨-, h1, h2⟩
    have hs : (S.filter fun c ↦ ({c, partner C c} : Finset _) = {a, partner C a}) =
        {a, partner C a} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨_, he⟩ ↦ by simpa [he] using (by simp : x ∈ ({x, partner C x} : Finset _)), ?_⟩
      rintro (rfl | rfl)
      · exact ⟨ha, rfl⟩
      · exact ⟨Finset.mem_filter.mpr ⟨(Set.toFinite C).mem_toFinset.mpr (partner_mem hC haC),
          by rwa [hpa, hammingDist_comm], by rwa [hpa, ne_comm]⟩, by rw [hpa, Finset.pair_comm]⟩
    rw [hs]; exact Finset.card_pair (partner_ne hC haC).symm
  have hsum := Finset.card_eq_sum_card_fiberwise (s := S) (t := P) fun _ ↦ mem_image_of_mem _
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm] at hsum
  have hP : (P : Set (Finset (ι → ZMod 2))) =
      {p | ∃ c c', IsTypeIPair C c c' ∧ c i ≠ c' i ∧ p = {c, c'}} := by
    ext p; simp only [P, S, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      (Set.toFinite C).mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨c, ⟨hc, d, n⟩, h⟩ ↦ ⟨c, partner C c, ⟨partner_spec hC hc, d⟩, n, h.symm⟩,
      fun ⟨c, _, hI, n, h⟩ ↦ let e := (isPartner_iff_eq_partner hC hI.1.1).mp hI.1
        ⟨c, ⟨hI.1.1, e ▸ hI.2, e ▸ n⟩, e ▸ h.symm⟩⟩
  rw [typeIPairDisagreeCount_def, ← hP, Nat.card_coe_set_eq, Set.ncard_coe_finset, ← hsum]
theorem typeIPairDisagreeCount_eq_filter_div_two {C : Set (ι → ZMod 2)} (hC : IsNP1CC C)
    (i : ι) : typeIPairDisagreeCount C i = ((Set.toFinite C).toFinset.filter (fun c ↦
      hammingDist c (partner C c) = 1 ∧ c i ≠ partner C c i)).card / 2 := by
  rw [← two_mul_typeIPairDisagreeCount hC i, Nat.mul_div_right _ (by decide)]
/-- A binary code `C ⊆ ι → ZMod 2` is a *balanced NP1CC* if it is Type A and every coordinate has
the same number of disagreeing Type I partner pairs. -/
@[expose] def IsBalancedNP1CC (C : Set (ι → ZMod 2)) : Prop :=
  IsTypeA C ∧ ∃ k : ℕ, ∀ i : ι, typeIPairDisagreeCount C i = k
theorem isBalancedNP1CC_def (C : Set (ι → ZMod 2)) : IsBalancedNP1CC C =
    (IsTypeA C ∧ ∃ k : ℕ, ∀ i : ι, typeIPairDisagreeCount C i = k) := rfl
@[simp, grind =] theorem isBalancedNP1CC_iff {C : Set (ι → ZMod 2)} :
    IsBalancedNP1CC C ↔ IsTypeA C ∧ ∃ k : ℕ, ∀ i : ι, typeIPairDisagreeCount C i = k := Iff.rfl
theorem IsBalancedNP1CC.isTypeA {C : Set (ι → ZMod 2)} (h : IsBalancedNP1CC C) : IsTypeA C := h.1
theorem IsBalancedNP1CC.isNP1CC {C : Set (ι → ZMod 2)} (h : IsBalancedNP1CC C) : IsNP1CC C :=
  h.1.isNP1CC
/-- Parameter characterization of balanced NP1CCs: length `2 ^ r` (`r ≥ 3`) and
`typeIPairDisagreeCount C i = 2 ^ (2 ^ r - 2 * r - 1)` for every coordinate `i`. -/
theorem isBalancedNP1CC_iff_pow {C : Set (ι → ZMod 2)} :
    IsBalancedNP1CC C ↔ IsTypeA C ∧ ∃ r : ℕ, 3 ≤ r ∧ Fintype.card ι = 2 ^ r ∧
      ∀ i : ι, typeIPairDisagreeCount C i = 2 ^ (2 ^ r - 2 * r - 1) := by
  classical
  refine ⟨fun ⟨hA, k, hk⟩ ↦ ?_, fun ⟨hA, r, _, _, hi⟩ ↦ ⟨hA, _, hi⟩⟩
  obtain ⟨r, _, hn, hcard⟩ := hA.isNP1CC.exists_params
  have hsum : 2 * ∑ i : ι, typeIPairDisagreeCount C i = Nat.card C := by
    rw [Finset.mul_sum]; simp_rw [two_mul_typeIPairDisagreeCount hA.isNP1CC, Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun c hc ↦ by
      have hd1 := hA.hammingDist_eq_one
        (partner_spec hA.isNP1CC ((Set.toFinite C).mem_toFinset.mp hc))
      simp only [hd1, true_and, ← Finset.card_filter]; exact hd1]
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← Nat.card_eq_card_finite_toFinset (Set.toFinite C)]
  rw [Finset.sum_congr rfl fun i _ ↦ hk i, sum_const, card_univ, hn, smul_eq_mul, hcard] at hsum
  have hk0 : 0 < k :=
    Nat.pos_of_ne_zero fun h ↦ (pow_pos (by decide : 0 < 2) _).ne (by simpa [h] using hsum)
  have hr3 : 3 ≤ r := by by_contra h; rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl <;> omega
  have h2r := two_mul_add_two_le_pow hr3
  have hpow : 2 * (2 ^ r * 2 ^ (2 ^ r - 2 * r - 1)) = 2 ^ (2 ^ r - r) := by
    rw [← mul_assoc, ← pow_succ', ← pow_add, show r + 1 + (2 ^ r - 2 * r - 1) = 2 ^ r - r by omega]
  exact ⟨hA, r, hr3, hn, fun i ↦ (hk i).trans <|
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 * 2 ^ r) (by nlinarith [hsum, hpow])⟩
/-- In a balanced NP1CC, every coordinate has at least one disagreeing partner pair. -/
theorem IsBalancedNP1CC.exists_disagreeing_partner {C : Set (ι → ZMod 2)}
    (h : IsBalancedNP1CC C) (i : ι) : ∃ c c', IsPartner C c c' ∧ c i ≠ c' i := by
  obtain ⟨_, r, _, _, hi⟩ := isBalancedNP1CC_iff_pow.mp h
  have hpos : 0 < typeIPairDisagreeCount C i := by rw [hi i]; positivity
  by_contra hemp; push Not at hemp
  have hmt : {p : Finset (ι → ZMod 2) | ∃ c c', IsTypeIPair C c c' ∧ c i ≠ c' i ∧ p = {c, c'}} =
      ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨c, c', hI, hne, _⟩ ↦ hne (hemp c c' hI.isPartner)
  rw [typeIPairDisagreeCount_def, hmt] at hpos; simp at hpos
private lemma typeIPairDisagreeCount_map {κ : Type*} [Fintype κ] (f : (ι → ZMod 2) ≃ (κ → ZMod 2))
    {C : Set (ι → ZMod 2)} {D : Set (κ → ZMod 2)} {i : ι} {k : κ}
    (hI : ∀ c c', IsTypeIPair C c c' ↔ IsTypeIPair D (f c) (f c'))
    (hne : ∀ c c', c i ≠ c' i ↔ f c k ≠ f c' k) :
    typeIPairDisagreeCount C i = typeIPairDisagreeCount D k := by
  classical
  exact Nat.card_congr
    { toFun := fun p ↦ ⟨p.1.image f, let ⟨c, c', hc, hci, hp⟩ := p.2; ⟨f c, f c',
        (hI c c').mp hc, (hne c c').mp hci,
        hp ▸ by rw [Finset.image_insert, Finset.image_singleton]⟩⟩
      invFun := fun q ↦ ⟨q.1.image f.symm, let ⟨d, d', hd, hdk, hq⟩ := q.2; ⟨f.symm d, f.symm d',
        (hI _ _).mpr (by simpa using hd), (hne _ _).mpr (by simpa using hdk),
        hq ▸ by rw [Finset.image_insert, Finset.image_singleton]⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by ext _; simp)
      right_inv := fun _ ↦ Subtype.ext (by ext _; simp) }
theorem typeIPairDisagreeCount_translateCode (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) (i : ι) :
    typeIPairDisagreeCount (translateCode e C) i = typeIPairDisagreeCount C i :=
  typeIPairDisagreeCount_map ⟨(e + ·), (e + ·), z2_cancel e, z2_cancel e⟩
    (fun c c' ↦ isTypeIPair_translateCode_iff e C c c')
    (fun _ _ ↦ ⟨fun h h' ↦ h (add_left_cancel h'), fun h h' ↦ h (congrArg (e i + ·) h')⟩)
theorem isBalancedNP1CC_translateCode_iff (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    IsBalancedNP1CC (translateCode e C) ↔ IsBalancedNP1CC C := by
  simp only [isBalancedNP1CC_iff, isTypeA_translateCode_iff, typeIPairDisagreeCount_translateCode]
theorem typeIPairDisagreeCount_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (C : Set (ι → ZMod 2)) (k : κ) : typeIPairDisagreeCount
      ((fun z : ι → ZMod 2 ↦ z ∘ e) '' C) k = typeIPairDisagreeCount C (e k) :=
  typeIPairDisagreeCount_map ⟨(· ∘ e.symm), (· ∘ e), fun _ ↦ by ext _; simp, fun _ ↦ by ext _; simp⟩
    (fun c c' ↦ isTypeIPair_equiv e C c c') (fun _ _ ↦ by simp)
theorem isBalancedNP1CC_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (C : Set (ι → ZMod 2)) :
    IsBalancedNP1CC ((fun z : ι → ZMod 2 ↦ z ∘ e) '' C) ↔ IsBalancedNP1CC C := by
  rw [isBalancedNP1CC_iff, isBalancedNP1CC_iff, isTypeA_equiv]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦ ⟨fun h i ↦ by
      simpa using (typeIPairDisagreeCount_equiv e C (e.symm i)).symm.trans (h (e.symm i)),
    fun h k ↦ (typeIPairDisagreeCount_equiv e C k).trans (h (e k))⟩
end BalancedDef

/-! ### 2. Self-dual sequences, cyclic windows, and the doubling step -/
section SelfDualAndWindows
/-- The self-dual sequence `[X, X̄]` of length `2 * m` associated with `X : Fin m → ZMod 2`. -/
@[expose] def selfDualSeq {m : ℕ} (X : Fin m → ZMod 2) : Fin (2 * m) → ZMod 2 :=
  fun j ↦ if h : j.val < m then X ⟨j.val, h⟩ else X ⟨j.val - m, by omega⟩ + 1
theorem selfDualSeq_def {m : ℕ} (X : Fin m → ZMod 2) : selfDualSeq X =
    fun j ↦ if h : j.val < m then X ⟨j.val, h⟩ else X ⟨j.val - m, by omega⟩ + 1 := rfl
@[simp] theorem selfDualSeq_apply_lt {m : ℕ} (X : Fin m → ZMod 2) (j : Fin (2 * m))
    (h : j.val < m) : selfDualSeq X j = X ⟨j.val, h⟩ := by rw [selfDualSeq_def]; simp [h]
@[simp] theorem selfDualSeq_apply_ge {m : ℕ} (X : Fin m → ZMod 2) (j : Fin (2 * m))
    (h : m ≤ j.val) : selfDualSeq X j = X ⟨j.val - m, by omega⟩ + 1 := by
  rw [selfDualSeq_def]; simp [show ¬ j.val < m by omega]
theorem selfDualSeq_castAdd {m : ℕ} (X : Fin m → ZMod 2) (j : Fin m) :
    selfDualSeq X (Fin.cast (by omega : m + m = 2 * m) (Fin.castAdd m j)) = X j := by
  rw [selfDualSeq_apply_lt _ _ (by simp [j.isLt])]; rfl
theorem selfDualSeq_natAdd {m : ℕ} (X : Fin m → ZMod 2) (j : Fin m) :
    selfDualSeq X (Fin.cast (by omega : m + m = 2 * m) (Fin.natAdd m j)) = X j + 1 := by
  rw [selfDualSeq_apply_ge _ _ (by simp)]; congr 2; ext; simp
theorem selfDualSeq_injective {m : ℕ} : Function.Injective (selfDualSeq (m := m)) := fun _ _ h ↦
  funext fun j ↦ by
    simpa [selfDualSeq_castAdd] using
      congrFun h (Fin.cast (by omega : m + m = 2 * m) (Fin.castAdd m j))
/-- A binary sequence `S : Fin (2 * n) → ZMod 2` is *self-dual* if `S j + S (j + n) = 1`. -/
@[expose] def IsSelfDualSeq {n : ℕ} (S : Fin (2 * n) → ZMod 2) : Prop :=
  ∀ j : Fin n, S (Fin.cast (by omega : n + n = 2 * n) (Fin.castAdd n j)) +
    S (Fin.cast (by omega : n + n = 2 * n) (Fin.natAdd n j)) = 1
theorem isSelfDualSeq_def {n : ℕ} (S : Fin (2 * n) → ZMod 2) : IsSelfDualSeq S = ∀ j : Fin n,
    S (Fin.cast (by omega : n + n = 2 * n) (Fin.castAdd n j)) +
      S (Fin.cast (by omega : n + n = 2 * n) (Fin.natAdd n j)) = 1 := rfl
@[simp, grind =] theorem isSelfDualSeq_iff {n : ℕ} {S : Fin (2 * n) → ZMod 2} :
    IsSelfDualSeq S ↔ ∀ j : Fin n, S (Fin.cast (by omega : n + n = 2 * n) (Fin.castAdd n j)) +
      S (Fin.cast (by omega : n + n = 2 * n) (Fin.natAdd n j)) = 1 := Iff.rfl
theorem isSelfDualSeq_selfDualSeq {m : ℕ} (X : Fin m → ZMod 2) : IsSelfDualSeq (selfDualSeq X) :=
  fun j ↦ by rw [selfDualSeq_castAdd, selfDualSeq_natAdd, ← add_assoc, z2_self, zero_add]
theorem isSelfDualSeq_iff_exists_selfDualSeq {m : ℕ} (S : Fin (2 * m) → ZMod 2) :
    IsSelfDualSeq S ↔ ∃ X : Fin m → ZMod 2, S = selfDualSeq X := by
  refine ⟨fun hS ↦ ⟨fun j ↦ S ⟨j.val, by omega⟩, funext fun k ↦ ?_⟩,
    fun ⟨X, hX⟩ ↦ hX ▸ isSelfDualSeq_selfDualSeq X⟩
  by_cases hk : k.val < m; · rw [selfDualSeq_apply_lt _ k hk]
  rw [selfDualSeq_apply_ge _ k (by omega)]; have hj := hS ⟨k.val - m, by omega⟩
  rw [show Fin.cast (by omega : m + m = 2 * m) (Fin.castAdd m ⟨k.val - m, by omega⟩) =
      ⟨k.val - m, by omega⟩ from rfl, show Fin.cast (by omega : m + m = 2 * m)
      (Fin.natAdd m ⟨k.val - m, by omega⟩) = k from Fin.ext (by simp; omega)] at hj
  have h' := congrArg (S ⟨k.val - m, by omega⟩ + ·) hj; rwa [← add_assoc, z2_self, zero_add] at h'
private lemma two_block_mod_eval {m : ℕ} (hm : 0 < m) (A B : Fin m → ZMod 2) (t : ℕ)
    (f : Fin (2 * m) → ZMod 2) (hlt : ∀ j (h : j.val < m), f j = A ⟨j.val, h⟩)
    (hge : ∀ j (h : m ≤ j.val), f j = B ⟨j.val - m, by omega⟩) :
    f ⟨t % (2 * m), Nat.mod_lt _ (by omega)⟩ = A ⟨t % m, Nat.mod_lt _ hm⟩ +
      ((t / m : ℕ) : ZMod 2) * (A ⟨t % m, Nat.mod_lt _ hm⟩ + B ⟨t % m, Nat.mod_lt _ hm⟩) := by
  have hdiv : t = 2 * m * (t / m / 2) + (m * (t / m % 2) + t % m) := by
    have := Nat.div_add_mod t m; have := Nat.div_add_mod (t / m) 2; nlinarith
  have hrm := Nat.mod_lt t hm; have := Nat.mod_lt (t / m) (by decide : 0 < 2)
  have hmod : t % (2 * m) = m * (t / m % 2) + t % m := by
    conv_lhs => rw [hdiv, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by nlinarith)]
  have hz : ((t / m : ℕ) : ZMod 2) = ((t / m % 2 : ℕ) : ZMod 2) := by rw [← ZMod.natCast_mod]
  rcases (by omega : t / m % 2 = 0 ∨ t / m % 2 = 1) with hq | hq <;>
    simp only [hq, mul_zero, zero_add, mul_one] at hmod
  · rw [hlt _ (by dsimp; omega), show (⟨t % (2 * m), _⟩ : Fin m) = ⟨t % m, hrm⟩ from Fin.ext hmod,
      hz, hq]; simp
  · rw [hge _ (by dsimp; omega), show (⟨t % (2 * m) - m, _⟩ : Fin m) = ⟨t % m, hrm⟩ from
      Fin.ext (by dsimp; omega), hz, hq, Nat.cast_one, one_mul]
    exact (by decide : ∀ a b : ZMod 2, b = a + (a + b)) _ _
private lemma selfDualSeq_mod_eval {m : ℕ} (hm : 0 < m) (X : Fin m → ZMod 2) (t : ℕ) :
    selfDualSeq X ⟨t % (2 * m), Nat.mod_lt _ (by omega)⟩ =
      X ⟨t % m, Nat.mod_lt _ hm⟩ + ((t / m : ℕ) : ZMod 2) := by
  rw [two_block_mod_eval hm X (fun j ↦ X j + 1) t (selfDualSeq X) (selfDualSeq_apply_lt X)
    (selfDualSeq_apply_ge X)]; simp_rw [← add_assoc, z2_self, zero_add, mul_one]
theorem selfDualSeq_mod_add {m : ℕ} (hm : 0 < m) (X : Fin m → ZMod 2) (t : ℕ) :
    selfDualSeq X ⟨(t + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ =
      selfDualSeq X ⟨t % (2 * m), Nat.mod_lt _ (by omega)⟩ + 1 := by
  rw [selfDualSeq_mod_eval hm X (t + m), selfDualSeq_mod_eval hm X t,
    show (⟨(t + m) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨t % m, Nat.mod_lt _ hm⟩ from
      Fin.ext (Nat.add_mod_right t m), Nat.add_div_right t hm]; push_cast; ring
/-- Length-`m` cyclic window of a length-`N` sequence `S` starting at `start`. -/
@[expose] def cyclicWindow (m N : ℕ) (S : Fin N → ZMod 2) (start : Fin N) :
    Fin m → ZMod 2 := fun k ↦ S ⟨(start.val + k.val) % N, Nat.mod_lt _ (Fin.pos start)⟩
theorem cyclicWindow_def (m N : ℕ) (S : Fin N → ZMod 2) (start : Fin N) :
    cyclicWindow m N S start =
      fun k ↦ S ⟨(start.val + k.val) % N, Nat.mod_lt _ (Fin.pos start)⟩ := rfl
@[simp] theorem cyclicWindow_apply (m N : ℕ) (S : Fin N → ZMod 2) (start : Fin N)
    (k : Fin m) : cyclicWindow m N S start k =
      S ⟨(start.val + k.val) % N, Nat.mod_lt _ (Fin.pos start)⟩ := rfl
theorem cyclicWindow_selfDualSeq_shift_half {m : ℕ} (hm : 0 < m)
    (X : Fin m → ZMod 2) (start : ℕ) :
    cyclicWindow m (2 * m) (selfDualSeq X) ⟨(start + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ =
      cyclicWindow m (2 * m) (selfDualSeq X) ⟨start % (2 * m), Nat.mod_lt _ (by omega)⟩ + 1 := by
  ext k; simp only [cyclicWindow_apply, Pi.add_apply, Pi.one_apply]
  rw [show (⟨((start + m) % (2 * m) + k.val) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
      ⟨(start + k.val + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ from
      Fin.ext (by dsimp; rw [Nat.mod_add_mod, add_right_comm]),
    show (⟨(start % (2 * m) + k.val) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
      ⟨(start + k.val) % (2 * m), Nat.mod_lt _ (by omega)⟩ from Fin.ext (Nat.mod_add_mod _ _ _)]
  exact selfDualSeq_mod_add hm X (start + k.val)
theorem even_hammingNorm_cyclicWindow_succ_iff {m : ℕ} (hm : 0 < m)
    {S : Fin (2 * m) → ZMod 2} (hS : IsSelfDualSeq S) (start : ℕ) :
    Even (hammingNorm (cyclicWindow m (2 * m) S
        ⟨(start + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩)) ↔
      Odd (hammingNorm (cyclicWindow m (2 * m) S ⟨start % (2 * m), Nat.mod_lt _ (by omega)⟩)) := by
  obtain ⟨X, rfl⟩ := (isSelfDualSeq_iff_exists_selfDualSeq S).mp hS
  let g : ℕ → ZMod 2 := fun k ↦ selfDualSeq X ⟨(start + k) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have htel : (∑ k ∈ range m, g (k + 1)) + g 0 = (∑ k ∈ range m, g k) + (g 0 + 1) := by
    rw [← sum_range_succ' g m, sum_range_succ g m]; congr 1
    simpa [g] using selfDualSeq_mod_add hm X start
  have hw (d : ℕ) : (∑ k : Fin m, cyclicWindow m (2 * m) (selfDualSeq X)
      ⟨(start + d) % (2 * m), Nat.mod_lt _ (by omega)⟩ k) = ∑ k ∈ range m, g (k + d) := by
    rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun k _ ↦
      congrArg (selfDualSeq X) (Fin.ext (by dsimp; rw [Nat.mod_add_mod]; congr 1; omega))
  have hdiff : (∑ k : Fin m, cyclicWindow m (2 * m) (selfDualSeq X)
        ⟨(start + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ k) +
      (∑ k : Fin m, cyclicWindow m (2 * m) (selfDualSeq X)
        ⟨start % (2 * m), Nat.mod_lt _ (by omega)⟩ k) = 1 := by
    have hw0 := hw 0; simp only [add_zero] at hw0; rw [hw 1, hw0]
    exact (by decide : ∀ a b c : ZMod 2, a + c = b + (c + 1) → a + b = 1) _ _ _ htel
  simp_rw [sum_eq_cast_hammingNorm] at hdiff
  rw [← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even]
  exact (by decide : ∀ a b : ZMod 2, a + b = 1 → (a = 0 ↔ b ≠ 0)) _ _ hdiff
/-- The set `\cE` of even-weight binary words of length `m` whose first bit is `0`. -/
@[expose] def evenPrefixZeroSet (m : ℕ) [NeZero m] : Set (Fin m → ZMod 2) :=
  {V | V 0 = 0 ∧ Even (hammingNorm V)}
theorem evenPrefixZeroSet_def (m : ℕ) [NeZero m] :
    evenPrefixZeroSet m = {V | V 0 = 0 ∧ Even (hammingNorm V)} := rfl
@[simp, grind =] theorem mem_evenPrefixZeroSet {m : ℕ} [NeZero m] {V : Fin m → ZMod 2} :
    V ∈ evenPrefixZeroSet m ↔ V 0 = 0 ∧ Even (hammingNorm V) := Iff.rfl
theorem natCard_evenPrefixZeroSet {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    Nat.card ↥(evenPrefixZeroSet m) = 2 ^ (m - 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 + 1 := ⟨m - 2, by omega⟩; rw [show d + 1 + 1 - 2 = d by omega]
  let w : (Fin d → ZMod 2) → (Fin (d + 1 + 1) → ZMod 2) :=
    fun u ↦ Fin.cons 0 (Fin.snoc u (∑ i, u i))
  let e : (Fin d → ZMod 2) ≃ ↥(evenPrefixZeroSet (d + 1 + 1)) :=
    { toFun := fun u ↦ ⟨w u, rfl, by
        rw [← ZMod.natCast_eq_zero_iff_even, ← sum_eq_cast_hammingNorm, Fin.sum_univ_succ]
        simp only [w, Fin.cons_zero, Fin.cons_succ, zero_add, Fin.sum_univ_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last]; exact z2_self _⟩
      invFun := fun V i ↦ V.1 i.castSucc.succ, left_inv := fun u ↦ funext fun i ↦ by simp [w]
      right_inv := fun V ↦ Subtype.ext <| funext fun j ↦ Fin.cases (by simpa [w] using V.2.1.symm)
        (fun k ↦ Fin.lastCases (by
          have hV : ∑ q : Fin (d + 1 + 1), V.1 q = 0 := by
            rw [sum_eq_cast_hammingNorm, ZMod.natCast_eq_zero_iff_even]; exact V.2.2
          rw [Fin.sum_univ_succ, show V.1 0 = 0 from V.2.1, zero_add, Fin.sum_univ_castSucc] at hV
          simp only [w, Fin.cons_succ, Fin.snoc_last]; exact z2_add0.mp hV)
          (fun i ↦ by simp [w, Fin.snoc_castSucc]) k) j }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_pi, prod_const, card_univ,
    Fintype.card_fin, ZMod.card]
/-- The first half `[V, X + V]` of length `2 * m` in the self-dual doubling step. -/
@[expose] def firstHalf {m : ℕ} (X V : Fin m → ZMod 2) : Fin (2 * m) → ZMod 2 :=
  fun j ↦ if h : j.val < m then V ⟨j.val, h⟩ else X ⟨j.val - m, by omega⟩ + V ⟨j.val - m, by omega⟩
theorem firstHalf_def {m : ℕ} (X V : Fin m → ZMod 2) : firstHalf X V = fun j ↦
    if h : j.val < m then V ⟨j.val, h⟩ else X ⟨j.val - m, by omega⟩ + V ⟨j.val - m, by omega⟩ := rfl
@[simp] theorem firstHalf_apply_lt {m : ℕ} (X V : Fin m → ZMod 2) (j : Fin (2 * m))
    (h : j.val < m) : firstHalf X V j = V ⟨j.val, h⟩ := by rw [firstHalf_def]; simp [h]
@[simp] theorem firstHalf_apply_ge {m : ℕ} (X V : Fin m → ZMod 2) (j : Fin (2 * m))
    (h : m ≤ j.val) : firstHalf X V j = X ⟨j.val - m, by omega⟩ + V ⟨j.val - m, by omega⟩ := by
  rw [firstHalf_def]; simp [show ¬ j.val < m by omega]
/-- The doubled self-dual pair `\cP_{iV} = ([V, X+V, V̄, X+V̄], [V, X'+V, V̄, X'+V̄])`. -/
@[expose] def doubleSelfDualPair {m : ℕ} (X X' V : Fin m → ZMod 2) :
    (Fin (2 * (2 * m)) → ZMod 2) × (Fin (2 * (2 * m)) → ZMod 2) :=
  (selfDualSeq (firstHalf X V), selfDualSeq (firstHalf X' V))
theorem doubleSelfDualPair_def {m : ℕ} (X X' V : Fin m → ZMod 2) : doubleSelfDualPair X X' V =
    (selfDualSeq (firstHalf X V), selfDualSeq (firstHalf X' V)) := rfl
theorem doubleSelfDualPair_block_form {m : ℕ} [NeZero m] (X X' V : Fin m → ZMod 2)
    (hX0 : X 0 = 0) (hX'0 : X' 0 = 0) (hV0 : V 0 = 0) :
    let p := doubleSelfDualPair X X' V
    IsSelfDualSeq p.1 ∧ IsSelfDualSeq p.2 ∧
      firstHalf X V 0 = 0 ∧ firstHalf X' V 0 = 0 ∧ (X + V) 0 = 0 ∧ (X' + V) 0 = 0 ∧
      (∀ j : Fin m, p.1 ⟨j.val, by have := j.isLt; omega⟩ = V j ∧
        p.1 ⟨j.val + m, by have := j.isLt; omega⟩ = X j + V j ∧
        p.1 ⟨j.val + 2 * m, by have := j.isLt; omega⟩ = V j + 1 ∧
        p.1 ⟨j.val + 3 * m, by have := j.isLt; omega⟩ = X j + V j + 1 ∧
        p.2 ⟨j.val, by have := j.isLt; omega⟩ = V j ∧
        p.2 ⟨j.val + m, by have := j.isLt; omega⟩ = X' j + V j ∧
        p.2 ⟨j.val + 2 * m, by have := j.isLt; omega⟩ = V j + 1 ∧
        p.2 ⟨j.val + 3 * m, by have := j.isLt; omega⟩ = X' j + V j + 1) := by
  have hm : 0 < m := NeZero.pos m
  have hb (Z : Fin m → ZMod 2) (j : Fin m) (hj : j.val < m := j.isLt) :
      selfDualSeq (firstHalf Z V) ⟨j.val, by omega⟩ = V j ∧
      selfDualSeq (firstHalf Z V) ⟨j.val + m, by omega⟩ = Z j + V j ∧
      selfDualSeq (firstHalf Z V) ⟨j.val + 2 * m, by omega⟩ = V j + 1 ∧
      selfDualSeq (firstHalf Z V) ⟨j.val + 3 * m, by omega⟩ = Z j + V j + 1 :=
    ⟨by rw [selfDualSeq_apply_lt _ _ (by dsimp; omega), firstHalf_apply_lt _ _ _ hj],
     by rw [selfDualSeq_apply_lt _ _ (by dsimp; omega), firstHalf_apply_ge _ _ _ (by dsimp; omega)]
        simp,
     by rw [selfDualSeq_apply_ge _ _ (by dsimp; omega), firstHalf_apply_lt _ _ _ (by dsimp; omega)]
        congr 2; exact Fin.ext (by dsimp; omega),
     by rw [selfDualSeq_apply_ge _ _ (by dsimp; omega), firstHalf_apply_ge _ _ _ (by dsimp; omega)]
        exact congrArg (fun x ↦ Z x + V x + 1) (Fin.ext (by dsimp; omega))⟩
  exact ⟨isSelfDualSeq_selfDualSeq _, isSelfDualSeq_selfDualSeq _,
    by rw [firstHalf_apply_lt _ _ 0 (by simp [hm])]; exact hV0,
    by rw [firstHalf_apply_lt _ _ 0 (by simp [hm])]; exact hV0,
    by simp [hX0, hV0], by simp [hX'0, hV0], fun j ↦ ⟨(hb X j).1, (hb X j).2.1, (hb X j).2.2.1,
      (hb X j).2.2.2, (hb X' j).1, (hb X' j).2.1, (hb X' j).2.2.1, (hb X' j).2.2.2⟩⟩
private lemma firstHalf_mod_eval {m : ℕ} (hm : 0 < m) (X V : Fin m → ZMod 2) (t : ℕ) :
    selfDualSeq (firstHalf X V) ⟨t % (2 * (2 * m)), Nat.mod_lt _ (by omega)⟩ =
      V ⟨t % m, Nat.mod_lt _ hm⟩ + ((t / m : ℕ) : ZMod 2) * X ⟨t % m, Nat.mod_lt _ hm⟩ +
        ((t / (2 * m) : ℕ) : ZMod 2) := by
  rw [selfDualSeq_mod_eval (by omega : 0 < 2 * m) (firstHalf X V) t,
    two_block_mod_eval hm V (fun j ↦ X j + V j) t (firstHalf X V) (firstHalf_apply_lt X V)
      (firstHalf_apply_ge X V)]; simp_rw [add_comm (X _) (V _), ← add_assoc, z2_self, zero_add]
theorem selfDualSeq_firstHalf_add_shift {m : ℕ} (hm : 0 < m) (X V : Fin m → ZMod 2) (t : ℕ) :
    selfDualSeq (firstHalf X V) ⟨t % (2 * (2 * m)), Nat.mod_lt _ (by omega)⟩ +
      selfDualSeq (firstHalf X V) ⟨(t + m) % (2 * (2 * m)), Nat.mod_lt _ (by omega)⟩ =
      selfDualSeq X ⟨t % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
  rw [firstHalf_mod_eval hm X V t, firstHalf_mod_eval hm X V (t + m), selfDualSeq_mod_eval hm X t,
    show (⟨(t + m) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨t % m, Nat.mod_lt _ hm⟩ from
      Fin.ext (Nat.add_mod_right t m), Nat.add_div_right t hm, show (t + m) / (2 * m) =
      (t / m + 1) / 2 by rw [mul_comm, ← Nat.div_div_eq_div_mul, Nat.add_div_right t hm],
    show t / (2 * m) = (t / m) / 2 by rw [mul_comm, ← Nat.div_div_eq_div_mul]]
  set a := t / m
  have h1 : (a : ZMod 2) + ((a + 1 : ℕ) : ZMod 2) = 1 := by
    push_cast; rw [← add_assoc, z2_self, zero_add]
  have h2 : ((a / 2 : ℕ) : ZMod 2) + (((a + 1) / 2 : ℕ) : ZMod 2) = (a : ZMod 2) := by
    rw [← Nat.cast_add, show a / 2 + (a + 1) / 2 = a by omega]
  generalize V ⟨t % m, Nat.mod_lt _ hm⟩ = v; generalize X ⟨t % m, Nat.mod_lt _ hm⟩ = x
  rw [show v + (a : ZMod 2) * x + ((a / 2 : ℕ) : ZMod 2) + (v + ((a + 1 : ℕ) : ZMod 2) * x +
    (((a + 1) / 2 : ℕ) : ZMod 2)) = (v + v) + ((a : ZMod 2) + ((a + 1 : ℕ) : ZMod 2)) * x +
    (((a / 2 : ℕ) : ZMod 2) + (((a + 1) / 2 : ℕ) : ZMod 2)) by ring, z2_self, h1, h2, zero_add,
    one_mul]
theorem doubleSelfDual_xor_window {m : ℕ} (hm : 0 < m)
    (X V : Fin m → ZMod 2) (start : Fin (2 * (2 * m))) :
    let W := cyclicWindow (2 * m) (2 * (2 * m)) (selfDualSeq (firstHalf X V)) start
    (fun j : Fin m ↦ W ⟨j.val, by omega⟩ + W ⟨j.val + m, by omega⟩) =
      cyclicWindow m (2 * m) (selfDualSeq X) ⟨start.val % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
  ext j; simp only [cyclicWindow_apply]
  rw [show (⟨(start.val + (j.val + m)) % (2 * (2 * m)), Nat.mod_lt _ (by omega)⟩ :
        Fin (2 * (2 * m))) = ⟨(start.val + j.val + m) % (2 * (2 * m)), Nat.mod_lt _ (by omega)⟩
      from Fin.ext (by dsimp; congr 1; omega),
    show (⟨(start.val % (2 * m) + j.val) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
      ⟨(start.val + j.val) % (2 * m), Nat.mod_lt _ (by omega)⟩ from Fin.ext (Nat.mod_add_mod _ _ _)]
  exact selfDualSeq_firstHalf_add_shift hm X V (start.val + j.val)
theorem selfDualSeq_firstHalf_same_X_add {m : ℕ} (hm : 0 < m) (X V₁ V₂ : Fin m → ZMod 2) (t : ℕ) :
    selfDualSeq (firstHalf X V₁) ⟨t % (2 * (2 * m)), Nat.mod_lt _ (by omega)⟩ +
      selfDualSeq (firstHalf X V₂) ⟨t % (2 * (2 * m)), Nat.mod_lt _ (by omega)⟩ =
      V₁ ⟨t % m, Nat.mod_lt _ hm⟩ + V₂ ⟨t % m, Nat.mod_lt _ hm⟩ := by
  rw [firstHalf_mod_eval hm X V₁ t, firstHalf_mod_eval hm X V₂ t]
  exact (by decide : ∀ v1 v2 a b : ZMod 2, (v1 + a + b) + (v2 + a + b) = v1 + v2) _ _ _ _
end SelfDualAndWindows

/-! ### 3. Inductive seed families and the recursive balanced NP1CC construction -/
section SeedRecursion
private local instance instNeZeroTwoPow (n : ℕ) : NeZero (2 ^ n) := ⟨by positivity⟩
/-- Casts `selfDualSeq X` (`X : Fin (2 ^ k) → ZMod 2`) to `Fin (2 ^ (k + 1)) → ZMod 2`. -/
@[expose] def powSelfDualSeq (k : ℕ) (X : Fin (2 ^ k) → ZMod 2) : Fin (2 ^ (k + 1)) → ZMod 2 :=
  fun j ↦ selfDualSeq X ⟨j.val, by rw [← pow_succ']; exact j.isLt⟩
theorem powSelfDualSeq_def (k : ℕ) (X : Fin (2 ^ k) → ZMod 2) : powSelfDualSeq k X =
    fun j ↦ selfDualSeq X ⟨j.val, by rw [← pow_succ']; exact j.isLt⟩ := rfl
@[simp] theorem powSelfDualSeq_apply (k : ℕ) (X : Fin (2 ^ k) → ZMod 2) (j : Fin (2 ^ (k + 1))) :
    powSelfDualSeq k X j = selfDualSeq X ⟨j.val, by rw [← pow_succ']; exact j.isLt⟩ := rfl
theorem powSelfDualSeq_injective (k : ℕ) : Function.Injective (powSelfDualSeq k) :=
  fun _ _ h ↦ selfDualSeq_injective <| funext fun j ↦ by
    simpa using congrFun h ⟨j.val, by rw [pow_succ']; exact j.isLt⟩
/-- Evaluation map sending `(p, b, start)` to its length-`2 ^ k` cyclic window. -/
@[expose] def seedWindowMap (k : ℕ)
    (P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2)))
    (idx : ↥P × Bool × Fin (2 ^ (k + 1))) : Fin (2 ^ k) → ZMod 2 :=
  cyclicWindow (2 ^ k) (2 ^ (k + 1)) (if idx.2.1 then idx.1.1.1 else idx.1.1.2) idx.2.2
theorem seedWindowMap_def (k : ℕ)
    (P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2)))
    (idx : ↥P × Bool × Fin (2 ^ (k + 1))) : seedWindowMap k P idx =
      cyclicWindow (2 ^ k) (2 ^ (k + 1)) (if idx.2.1 then idx.1.1.1 else idx.1.1.2) idx.2.2 := rfl
@[simp] theorem seedWindowMap_apply (k : ℕ)
    (P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2)))
    (idx : ↥P × Bool × Fin (2 ^ (k + 1))) (j : Fin (2 ^ k)) : seedWindowMap k P idx j =
      (if idx.2.1 then idx.1.1.1 else idx.1.1.2)
        ⟨(idx.2.2.val + j.val) % 2 ^ (k + 1), Nat.mod_lt _ (by positivity)⟩ := rfl
/-- The length-`2 ^ k` binary code formed by all cyclic windows of all sequence pairs in `P`. -/
@[expose] def seedWindowCode (k : ℕ)
    (P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2))) :
    Set (Fin (2 ^ k) → ZMod 2) := Set.range (seedWindowMap k P)
theorem seedWindowCode_def (k : ℕ)
    (P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2))) :
    seedWindowCode k P = Set.range (seedWindowMap k P) := rfl
@[simp, grind =] theorem mem_seedWindowCode {k : ℕ}
    {P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2))}
    {w : Fin (2 ^ k) → ZMod 2} :
    w ∈ seedWindowCode k P ↔ ∃ idx, seedWindowMap k P idx = w := Iff.rfl
/-- Predicate capturing a valid family `P` of `2 ^ (2 ^ k - 2 * k - 2)` pairs of
length-`2 ^ (k+1)` self-dual sequences at log-length `k ≥ 3` (`main.tex` lines 1609–1644). -/
@[expose] def IsBalancedSeedFamily (k : ℕ)
    (P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2))) : Prop :=
  3 ≤ k ∧ P.card = 2 ^ (2 ^ k - 2 * k - 2) ∧
    (∀ p ∈ P, ∃ X X' : Fin (2 ^ k) → ZMod 2, X 0 = 0 ∧ X' 0 = 0 ∧
      (∀ j : Fin (2 ^ k), j ≠ ⟨2 ^ k - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ → X' j = X j) ∧
      X' ⟨2 ^ k - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ =
        X ⟨2 ^ k - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ + 1 ∧
      p.1 = powSelfDualSeq k X ∧ p.2 = powSelfDualSeq k X') ∧
    Function.Injective (seedWindowMap k P) ∧ IsBalancedNP1CC (seedWindowCode k P)
theorem isBalancedSeedFamily_def (k : ℕ)
    (P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2))) :
    IsBalancedSeedFamily k P = (3 ≤ k ∧ P.card = 2 ^ (2 ^ k - 2 * k - 2) ∧
      (∀ p ∈ P, ∃ X X' : Fin (2 ^ k) → ZMod 2, X 0 = 0 ∧ X' 0 = 0 ∧
        (∀ j : Fin (2 ^ k), j ≠ ⟨2 ^ k - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ → X' j = X j) ∧
        X' ⟨2 ^ k - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ =
          X ⟨2 ^ k - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ + 1 ∧
        p.1 = powSelfDualSeq k X ∧ p.2 = powSelfDualSeq k X') ∧
      Function.Injective (seedWindowMap k P) ∧ IsBalancedNP1CC (seedWindowCode k P)) := rfl
/-- Extracting the first half of a sequence `S : Fin (2 ^ (k + 1)) → ZMod 2`. -/
@[expose] def prefixHalf (k : ℕ) (S : Fin (2 ^ (k + 1)) → ZMod 2) : Fin (2 ^ k) → ZMod 2 :=
  fun j ↦ S ⟨j.val, by have := j.isLt; rw [pow_succ']; omega⟩
theorem prefixHalf_def (k : ℕ) (S : Fin (2 ^ (k + 1)) → ZMod 2) :
    prefixHalf k S = fun j ↦ S ⟨j.val, by have := j.isLt; rw [pow_succ']; omega⟩ := rfl
@[simp] theorem prefixHalf_apply (k : ℕ) (S : Fin (2 ^ (k + 1)) → ZMod 2) (j : Fin (2 ^ k)) :
    prefixHalf k S j = S ⟨j.val, by have := j.isLt; rw [pow_succ']; omega⟩ := rfl
@[simp] theorem prefixHalf_powSelfDualSeq (k : ℕ) (X : Fin (2 ^ k) → ZMod 2) :
    prefixHalf k (powSelfDualSeq k X) = X := by ext j; simp [prefixHalf_apply, j.isLt]
/-- Doubling a pair `p = (S₁, S₂)` with `V : Fin (2 ^ k) → ZMod 2` to length `2 ^ (k + 2)`. -/
@[expose] def doublePowPair (k : ℕ)
    (p : (Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2)) (V : Fin (2 ^ k) → ZMod 2) :
    (Fin (2 ^ (k + 2)) → ZMod 2) × (Fin (2 ^ (k + 2)) → ZMod 2) :=
  (powSelfDualSeq (k + 1) fun j ↦
     firstHalf (prefixHalf k p.1) V ⟨j.val, by rw [← pow_succ']; exact j.isLt⟩,
   powSelfDualSeq (k + 1) fun j ↦
     firstHalf (prefixHalf k p.2) V ⟨j.val, by rw [← pow_succ']; exact j.isLt⟩)
theorem doublePowPair_def (k : ℕ)
    (p : (Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2)) (V : Fin (2 ^ k) → ZMod 2) :
    doublePowPair k p V = (powSelfDualSeq (k + 1) fun j ↦
        firstHalf (prefixHalf k p.1) V ⟨j.val, by rw [← pow_succ']; exact j.isLt⟩,
      powSelfDualSeq (k + 1) fun j ↦
        firstHalf (prefixHalf k p.2) V ⟨j.val, by rw [← pow_succ']; exact j.isLt⟩) := rfl
/-- The recursive doubling map sending `P` at level `k` to `P'` at level `k + 1`. -/
@[expose] def nextBalancedSeedFamily (k : ℕ)
    (P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2))) :
    Finset ((Fin (2 ^ (k + 2)) → ZMod 2) × (Fin (2 ^ (k + 2)) → ZMod 2)) :=
  (P ×ˢ Finset.univ.filter (fun V : Fin (2 ^ k) → ZMod 2 ↦
    V 0 = 0 ∧ hammingNorm V % 2 = 0)).image fun q ↦ doublePowPair k q.1 q.2
theorem nextBalancedSeedFamily_def (k : ℕ)
    (P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2))) :
    nextBalancedSeedFamily k P = (P ×ˢ Finset.univ.filter (fun V : Fin (2 ^ k) → ZMod 2 ↦
      V 0 = 0 ∧ hammingNorm V % 2 = 0)).image fun q ↦ doublePowPair k q.1 q.2 := rfl
theorem mem_nextBalancedSeedFamily {k : ℕ}
    {P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2))}
    {q : (Fin (2 ^ (k + 2)) → ZMod 2) × (Fin (2 ^ (k + 2)) → ZMod 2)} :
    q ∈ nextBalancedSeedFamily k P ↔
      ∃ p ∈ P, ∃ V ∈ evenPrefixZeroSet (2 ^ k), doublePowPair k p V = q := by
  rw [nextBalancedSeedFamily_def, Finset.mem_image]
  refine ⟨fun ⟨⟨p, V⟩, hm, hq⟩ ↦ ?_, fun ⟨p, hp, V, hV, hq⟩ ↦ ⟨(p, V), Finset.mem_product.mpr
    ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV.1, Nat.even_iff.mp hV.2⟩⟩, hq⟩⟩
  obtain ⟨hp, hV⟩ := Finset.mem_product.mp hm; have hV' := (Finset.mem_filter.mp hV).2
  exact ⟨p, hp, V, ⟨hV'.1, Nat.even_iff.mpr hV'.2⟩, hq⟩

private abbrev SeqPair (k : ℕ) := (Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2)
private abbrev IsPairedSeq (k : ℕ) (p : SeqPair k) : Prop :=
  ∃ X X' : Fin (2 ^ k) → ZMod 2, X 0 = 0 ∧ X' 0 = 0 ∧
    (∀ j : Fin (2 ^ k), j ≠ ⟨2 ^ k - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ → X' j = X j) ∧
    X' ⟨2 ^ k - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ =
      X ⟨2 ^ k - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ + 1 ∧
    p.1 = powSelfDualSeq k X ∧ p.2 = powSelfDualSeq k X'
private def splitL {k : ℕ} (w : Fin (2 ^ (k + 1)) → ZMod 2) (j : Fin (2 ^ k)) : ZMod 2 :=
  w ⟨j.val, by rw [pow_succ']; omega⟩
private def splitR {k : ℕ} (w : Fin (2 ^ (k + 1)) → ZMod 2) (j : Fin (2 ^ k)) : ZMod 2 :=
  w ⟨j.val + 2 ^ k, by rw [pow_succ']; omega⟩
private lemma hdist_splitLR {k : ℕ} (a b : Fin (2 ^ (k + 1)) → ZMod 2) :
    hammingDist a b = hammingDist (splitL a) (splitL b) + hammingDist (splitR a) (splitR b) := by
  rw [hammingDist, hammingDist, hammingDist, card_filter, card_filter, card_filter]
  let e : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
    finSumFinEquiv.trans (Fin.castOrderIso (by ring : 2 ^ k + 2 ^ k = 2 ^ (k + 1))).toEquiv
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; refine congrArg₂ (· + ·) rfl
    (sum_congr rfl fun j _ ↦ by rw [show e (Sum.inr j) = ⟨j.val + 2 ^ k, by rw [pow_succ']; omega⟩
      from Fin.ext (by simp [e])]; rfl)
private lemma hnorm_add1_sub {n : ℕ} (v : Fin n → ZMod 2) :
    hammingNorm (v + 1) = n - hammingNorm v := by
  rw [hammingNorm, hammingNorm, card_filter, card_filter]
  have hs : ∑ i : Fin n, ((if v i ≠ 0 then 1 else 0) + (if (v + 1) i ≠ 0 then 1 else 0)) = n :=
    (sum_congr rfl fun i _ ↦ (by decide : ∀ a : ZMod 2,
      (if a ≠ 0 then 1 else 0) + (if a + 1 ≠ 0 then 1 else 0) = 1) (v i)).trans (by simp)
  rw [sum_add_distrib] at hs; omega
private lemma powSelfDualSeq_mod {k : ℕ} (X : Fin (2 ^ k) → ZMod 2) (t : ℕ) :
    powSelfDualSeq k X ⟨t % 2 ^ (k + 1), Nat.mod_lt _ (by positivity)⟩ =
      X ⟨t % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ + ((t / 2 ^ k : ℕ) : ZMod 2) := by
  rw [powSelfDualSeq_apply, show (⟨(⟨t % 2 ^ (k + 1), Nat.mod_lt _ (by positivity)⟩ :
      Fin (2 ^ (k + 1))).val, by rw [← pow_succ']; exact Nat.mod_lt _ (by positivity)⟩ :
      Fin (2 * 2 ^ k)) = ⟨t % (2 * 2 ^ k), Nat.mod_lt _ (by positivity)⟩ from
    Fin.ext (by dsimp; rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring])]
  exact selfDualSeq_mod_eval (by positivity) X t
private lemma doublePowPair_eval {k : ℕ} (X X' V : Fin (2 ^ k) → ZMod 2) (b : Bool) (t : ℕ) :
    (if b then (doublePowPair k (powSelfDualSeq k X, powSelfDualSeq k X') V).1
      else (doublePowPair k (powSelfDualSeq k X, powSelfDualSeq k X') V).2)
      ⟨t % 2 ^ (k + 2), Nat.mod_lt _ (by positivity)⟩ =
      selfDualSeq (firstHalf (if b then X else X') V)
        ⟨t % (2 * (2 * 2 ^ k)), Nat.mod_lt _ (by positivity)⟩ := by
  have hZ (Z : Fin (2 ^ k) → ZMod 2) : (powSelfDualSeq (k + 1) fun j ↦
      firstHalf Z V ⟨j.val, by rw [← pow_succ']; exact j.isLt⟩)
      ⟨t % 2 ^ (k + 2), Nat.mod_lt _ (by positivity)⟩ =
      selfDualSeq (firstHalf Z V) ⟨t % (2 * (2 * 2 ^ k)), Nat.mod_lt _ (by positivity)⟩ := by
    rw [powSelfDualSeq_apply]
    have hreidx : ∀ (m n : ℕ) (h : m = n) (f : Fin m → ZMod 2) (j : Fin (2 * n)),
        selfDualSeq (fun i : Fin n ↦ f ⟨i.val, h ▸ i.isLt⟩) j =
          selfDualSeq f ⟨j.val, by omega⟩ := fun _ _ h _ _ ↦ by subst h; rfl
    rw [hreidx (2 * 2 ^ k) (2 ^ (k + 1)) (by ring)]
    exact congrArg _ (Fin.ext (by dsimp; rw [show 2 * (2 * 2 ^ k) = 2 ^ (k + 2) by ring]))
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, doublePowPair_def,
    prefixHalf_powSelfDualSeq] <;> exact hZ _
private lemma doublePowPair_injOn {k : ℕ} {P : Finset (SeqPair k)} (hP : IsBalancedSeedFamily k P) :
    Set.InjOn (fun q : SeqPair k × (Fin (2 ^ k) → ZMod 2) ↦ doublePowPair k q.1 q.2)
      ((P ×ˢ Finset.univ.filter (fun V : Fin (2 ^ k) → ZMod 2 ↦
        V 0 = 0 ∧ hammingNorm V % 2 = 0) : Finset _) : Set _) := by
  rintro ⟨p₁, V₁⟩ h₁ ⟨p₂, V₂⟩ h₂ heq; rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
  obtain ⟨X₁, X₁', _, _, _, _, hp₁₁, hp₁₂⟩ := hP.2.2.1 p₁ h₁.1
  obtain ⟨X₂, X₂', _, _, _, _, hp₂₁, hp₂₂⟩ := hP.2.2.1 p₂ h₂.1
  have h1 := powSelfDualSeq_injective (k + 1)
    (by simpa [doublePowPair_def] using congrArg Prod.fst heq)
  have h2 := powSelfDualSeq_injective (k + 1)
    (by simpa [doublePowPair_def] using congrArg Prod.snd heq)
  have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hV : V₁ = V₂ := funext fun j ↦ by
    have hj : j.val < 2 * 2 ^ k := by have := j.isLt; omega
    have h0 := congrFun h1 ⟨j.val, by rw [h2k]; exact hj⟩; dsimp only at h0
    rwa [firstHalf_apply_lt _ _ ⟨j.val, hj⟩ j.isLt, firstHalf_apply_lt _ _ ⟨j.val, hj⟩ j.isLt] at h0
  subst hV
  have extS {S₁ S₂ : Fin (2 ^ (k + 1)) → ZMod 2}
      (hf : (fun j : Fin (2 ^ (k + 1)) ↦ firstHalf (prefixHalf k S₁) V₁
          ⟨j.val, by rw [← pow_succ']; exact j.isLt⟩) = fun j ↦
          firstHalf (prefixHalf k S₂) V₁ ⟨j.val, by rw [← pow_succ']; exact j.isLt⟩) :
      prefixHalf k S₁ = prefixHalf k S₂ := funext fun j ↦ by
    have h0 := congrFun hf ⟨j.val + 2 ^ k, by rw [pow_succ']; omega⟩; dsimp only at h0
    rw [firstHalf_apply_ge _ _ _ (by dsimp; omega),
      firstHalf_apply_ge _ _ _ (by dsimp; omega)] at h0
    simpa [show (⟨(⟨j.val + 2 ^ k, by rw [← pow_succ']; omega⟩ : Fin (2 * 2 ^ k)).val - 2 ^ k,
      by omega⟩ : Fin (2 ^ k)) = j from Fin.ext (by dsimp; omega)] using add_right_cancel h0
  have e1 := extS h1; have e2 := extS h2
  rw [hp₁₁, hp₂₁, prefixHalf_powSelfDualSeq, prefixHalf_powSelfDualSeq] at e1
  rw [hp₁₂, hp₂₂, prefixHalf_powSelfDualSeq, prefixHalf_powSelfDualSeq] at e2
  exact Prod.ext (Prod.ext (hp₁₁.trans (e1 ▸ hp₂₁.symm)) (hp₁₂.trans (e2 ▸ hp₂₂.symm))) rfl
private lemma seedWindowMap_next_xor {k : ℕ} {P : Finset (SeqPair k)}
    (hP : IsBalancedSeedFamily k P) {p q} (hp : p ∈ P) (hq : q ∈ nextBalancedSeedFamily k P)
    {V : Fin (2 ^ k) → ZMod 2} (hq_eq : doublePowPair k p V = q)
    (b : Bool) (s : Fin (2 ^ (k + 2))) :
    splitL (seedWindowMap (k + 1) (nextBalancedSeedFamily k P) (⟨q, hq⟩, b, s)) +
      splitR (seedWindowMap (k + 1) (nextBalancedSeedFamily k P) (⟨q, hq⟩, b, s)) =
      seedWindowMap k P (⟨p, hp⟩, b, ⟨s.val % 2 ^ (k + 1), Nat.mod_lt _ (by positivity)⟩) := by
  obtain ⟨X, X', _, _, _, _, hp₁, hp₂⟩ := hP.2.2.1 p hp
  have hp_eq : p = (powSelfDualSeq k X, powSelfDualSeq k X') := Prod.ext hp₁ hp₂
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  ext j; simp only [Pi.add_apply, splitL, splitR, seedWindowMap_apply, ← hq_eq, hp_eq]
  rw [show (⟨(s.val + (j.val + 2 ^ k)) % 2 ^ (k + 2), Nat.mod_lt _ (by positivity)⟩ :
      Fin (2 ^ (k + 2))) = ⟨(s.val + j.val + 2 ^ k) % 2 ^ (k + 2), Nat.mod_lt _ (by positivity)⟩
      from Fin.ext (by dsimp; congr 1; ring), doublePowPair_eval X X' V b (s.val + j.val),
    doublePowPair_eval X X' V b (s.val + j.val + 2 ^ k),
    selfDualSeq_firstHalf_add_shift (by positivity) (if b then X else X') V (s.val + j.val)]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, powSelfDualSeq_apply] <;>
    exact congrArg _ (Fin.ext (by dsimp; rw [Nat.mod_add_mod, h2]))
private lemma mod_half_cases {M : ℕ} {a b : Fin (2 * M)} (hm : a.val % M = b.val % M) :
    a = b ∨ (a ≠ b ∧ ∀ j, (b.val + j) % (2 * M) = (a.val + j + M) % (2 * M)) := by
  have hlt (x : Fin (2 * M)) : x.val % M = if x.val < M then x.val else x.val - M := by
    split_ifs with h; · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp h), Nat.mod_eq_of_lt (by have := x.isLt; omega)]
  rw [hlt a, hlt b] at hm; split_ifs at hm with ha hb
  · exact Or.inl (Fin.ext hm)
  · exact Or.inr ⟨fun e ↦ by subst e; omega, fun j ↦ by congr 1; omega⟩
  · exact Or.inr ⟨fun e ↦ by subst e; omega, fun j ↦ by
      rw [show a.val + j + M = 2 * M + (b.val + j) by omega, Nat.add_mod_left]⟩
  · exact Or.inl (Fin.ext (by omega))
private lemma splitL_next_hdist {k : ℕ} (P' : Finset (SeqPair (k + 1))) (b : Bool)
    (s₁ s₂ : Fin (2 ^ (k + 2))) (q₁ q₂ : ↥P') (V₁ V₂ : Fin (2 ^ k) → ZMod 2) (c : ZMod 2)
    (hc : ∀ j : Fin (2 ^ k), splitL (seedWindowMap (k + 1) P' (q₁, b, s₁)) j +
      splitL (seedWindowMap (k + 1) P' (q₂, b, s₂)) j =
      V₁ (shiftEquiv (by positivity) s₁.val j) + V₂ (shiftEquiv (by positivity) s₁.val j) + c) :
    hammingDist (splitL (seedWindowMap (k + 1) P' (q₁, b, s₁)))
      (splitL (seedWindowMap (k + 1) P' (q₂, b, s₂))) =
      if c = 0 then hammingDist V₁ V₂ else 2 ^ k - hammingDist V₁ V₂ := by
  have hadd : splitL (seedWindowMap (k + 1) P' (q₁, b, s₁)) +
      splitL (seedWindowMap (k + 1) P' (q₂, b, s₂)) =
      (V₁ ∘ shiftEquiv (by positivity) s₁.val + V₂ ∘ shiftEquiv (by positivity) s₁.val) +
        fun _ ↦ c := funext hc
  rw [hdist_add, hadd]; split_ifs with hc0
  · subst hc0; rw [show (fun _ : Fin (2 ^ k) ↦ (0 : ZMod 2)) = 0 from rfl, add_zero,
      ← hdist_add, Equiv.hammingDist_comp]
  · have hc1 : c = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c hc0
    subst hc1; rw [show (fun _ : Fin (2 ^ k) ↦ (1 : ZMod 2)) = 1 from rfl,
      hnorm_add1_sub, ← hdist_add, Equiv.hammingDist_comp]
private lemma splitL_next_cases {k : ℕ} {P : Finset (SeqPair k)} (hP : IsBalancedSeedFamily k P)
    (i₁ i₂ : ↥(nextBalancedSeedFamily k P) × Bool × Fin (2 ^ (k + 2)))
    (hxor : splitL (seedWindowMap (k + 1) (nextBalancedSeedFamily k P) i₁) +
        splitR (seedWindowMap (k + 1) (nextBalancedSeedFamily k P) i₁) =
      splitL (seedWindowMap (k + 1) (nextBalancedSeedFamily k P) i₂) +
        splitR (seedWindowMap (k + 1) (nextBalancedSeedFamily k P) i₂)) :
    ∃ V₁ ∈ evenPrefixZeroSet (2 ^ k), ∃ V₂ ∈ evenPrefixZeroSet (2 ^ k), ∃ p ∈ P,
      doublePowPair k p V₁ = i₁.1.1 ∧ doublePowPair k p V₂ = i₂.1.1 ∧ i₁.2.1 = i₂.2.1 ∧
      ((i₁.2.2 = i₂.2.2 ∧
          hammingDist (splitL (seedWindowMap (k + 1) (nextBalancedSeedFamily k P) i₁))
            (splitL (seedWindowMap (k + 1) (nextBalancedSeedFamily k P) i₂)) =
            hammingDist V₁ V₂) ∨
       (i₁.2.2 ≠ i₂.2.2 ∧
          hammingDist (splitL (seedWindowMap (k + 1) (nextBalancedSeedFamily k P) i₁))
            (splitL (seedWindowMap (k + 1) (nextBalancedSeedFamily k P) i₂)) =
            2 ^ k - hammingDist V₁ V₂)) := by
  rcases i₁ with ⟨⟨q₁, hq₁⟩, b₁, s₁⟩; rcases i₂ with ⟨⟨q₂, hq₂⟩, b₂, s₂⟩
  obtain ⟨p₁, hp₁, V₁, hV₁, hq₁_eq⟩ := mem_nextBalancedSeedFamily.mp hq₁
  obtain ⟨p₂, hp₂, V₂, hV₂, hq₂_eq⟩ := mem_nextBalancedSeedFamily.mp hq₂
  rw [seedWindowMap_next_xor hP hp₁ hq₁ hq₁_eq b₁ s₁,
    seedWindowMap_next_xor hP hp₂ hq₂ hq₂_eq b₂ s₂] at hxor
  have hidx := hP.2.2.2.1 hxor; have hp_eq : p₁ = p₂ := congrArg (fun x ↦ x.1.1) hidx
  have hb_eq : b₁ = b₂ := congrArg (fun x ↦ x.2.1) hidx
  have hs_mod : s₁.val % 2 ^ (k + 1) = s₂.val % 2 ^ (k + 1) := congrArg (fun x ↦ x.2.2.val) hidx
  subst hp_eq hb_eq; obtain ⟨X, X', _, _, _, _, hp₁₁, hp₁₂⟩ := hP.2.2.1 p₁ hp₁
  have hp_eq' : p₁ = (powSelfDualSeq k X, powSelfDualSeq k X') := Prod.ext hp₁₁ hp₁₂
  let P' := nextBalancedSeedFamily k P
  have ev (V : Fin (2 ^ k) → ZMod 2) {q} (hq : doublePowPair k p₁ V = q) (hq' : q ∈ P')
      (s : Fin (2 ^ (k + 2))) (j : Fin (2 ^ k)) :
      splitL (seedWindowMap (k + 1) P' (⟨q, hq'⟩, b₁, s)) j =
        selfDualSeq (firstHalf (if b₁ then X else X') V)
          ⟨(s.val + j.val) % (2 * (2 * 2 ^ k)), Nat.mod_lt _ (by positivity)⟩ := by
    simp only [splitL, seedWindowMap_apply, ← hq, hp_eq']; exact doublePowPair_eval X X' V b₁ _
  have h2M : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
  refine ⟨V₁, hV₁, V₂, hV₂, p₁, hp₁, hq₁_eq, hq₂_eq, rfl, ?_⟩
  rcases mod_half_cases (a := (⟨s₁.val, h2M ▸ s₁.isLt⟩ : Fin (2 * 2 ^ (k + 1))))
      (b := ⟨s₂.val, h2M ▸ s₂.isLt⟩) hs_mod with ha | ⟨hne, hsh⟩
  · have hs : s₁ = s₂ := Fin.ext (congrArg (Fin.val : Fin (2 * 2 ^ (k + 1)) → ℕ) ha)
    refine Or.inl ⟨hs, ?_⟩
    simpa using splitL_next_hdist P' b₁ s₁ s₂ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ V₁ V₂ 0 fun j ↦ by
      rw [ev V₁ hq₁_eq hq₁ s₁ j, ev V₂ hq₂_eq hq₂ s₂ j, hs, add_zero]
      exact selfDualSeq_firstHalf_same_X_add (by positivity) _ V₁ V₂ _
  · refine Or.inr ⟨fun e ↦ hne (Fin.ext (congrArg (Fin.val : Fin (2 ^ (k + 2)) → ℕ) e)), ?_⟩
    simpa using splitL_next_hdist P' b₁ s₁ s₂ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ V₁ V₂ 1 fun j ↦ by
      rw [ev V₁ hq₁_eq hq₁ s₁ j, ev V₂ hq₂_eq hq₂ s₂ j,
        show (⟨(s₂.val + j.val) % (2 * (2 * 2 ^ k)), Nat.mod_lt _ (by positivity)⟩ :
          Fin (2 * (2 * 2 ^ k))) = ⟨(s₁.val + j.val + 2 * 2 ^ k) % (2 * (2 * 2 ^ k)),
          Nat.mod_lt _ (by positivity)⟩ from Fin.ext (by
            have := hsh j.val; dsimp at this ⊢
            rwa [show 2 * 2 ^ (k + 1) = 2 * (2 * 2 ^ k) by ring,
              show 2 ^ (k + 1) = 2 * 2 ^ k by ring] at this),
        selfDualSeq_mod_add (m := 2 * 2 ^ k) (by positivity) (firstHalf _ V₂) _, ← add_assoc,
        selfDualSeq_firstHalf_same_X_add (by positivity) _ V₁ V₂ _]; rfl
/-- **`\label{lem:wordsCdistinct}`**: all `2 * P'.card * 2 ^ (k + 2)` length-`2 ^ (k + 1)`
cyclic windows produced by `nextBalancedSeedFamily k P` are pairwise distinct. -/
theorem lem_wordsCdistinct {k : ℕ}
    {P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2))}
    (hP : IsBalancedSeedFamily k P) :
    Function.Injective (seedWindowMap (k + 1) (nextBalancedSeedFamily k P)) := by
  rintro ⟨⟨q₁, hq₁⟩, b₁, s₁⟩ ⟨⟨q₂, hq₂⟩, b₂, s₂⟩ hwin
  obtain ⟨V₁, hV₁, V₂, hV₂, _, _, hq₁_eq, hq₂_eq, hb, ⟨hs, hd⟩ | ⟨_, hd⟩⟩ :=
    splitL_next_cases hP (⟨q₁, hq₁⟩, b₁, s₁) (⟨q₂, hq₂⟩, b₂, s₂)
      (congrArg (fun w ↦ splitL w + splitR w) hwin)
  · dsimp at hb hs hd; subst hb hs; rw [congrArg splitL hwin, hammingDist_self] at hd
    obtain rfl := hammingDist_eq_zero.mp hd.symm; obtain rfl : q₁ = q₂ := hq₁_eq.symm.trans hq₂_eq
    rfl
  · rw [congrArg splitL hwin, hammingDist_self] at hd
    have hsub : (Finset.univ.filter fun j : Fin (2 ^ k) ↦ V₁ j ≠ V₂ j) ⊆ Finset.univ.erase 0 :=
      Finset.subset_erase.mpr ⟨Finset.subset_univ _, fun h ↦
        (Finset.mem_filter.mp h).2 (hV₁.1.trans hV₂.1.symm)⟩
    have hle : hammingDist V₁ V₂ ≤ 2 ^ k - 1 := by
      simpa [hammingDist, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (2 ^ k)))] using
        Finset.card_le_card hsub
    have hpos : 0 < 2 ^ k := by positivity
    omega
/-- Cardinality of `nextBalancedSeedFamily k P` is `2 ^ (2 ^ (k + 1) - 2 * (k + 1) - 2)`. -/
theorem card_nextBalancedSeedFamily {k : ℕ}
    {P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2))}
    (hP : IsBalancedSeedFamily k P) :
    (nextBalancedSeedFamily k P).card = 2 ^ (2 ^ (k + 1) - 2 * (k + 1) - 2) := by
  classical
  rw [nextBalancedSeedFamily_def, Finset.card_image_of_injOn (doublePowPair_injOn hP),
    Finset.card_product, hP.2.1]
  have hE : (Finset.univ.filter fun V : Fin (2 ^ k) → ZMod 2 ↦
      V 0 = 0 ∧ hammingNorm V % 2 = 0).card = Nat.card ↥(evenPrefixZeroSet (2 ^ k)) := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext V
    simp [mem_evenPrefixZeroSet, Nat.even_iff]
  rw [hE, natCard_evenPrefixZeroSet (le_trans (by decide : 2 ≤ 2 ^ 3)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hP.1)), ← pow_add]
  have hle1 := two_mul_add_two_le_pow hP.1; have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  congr 1; rw [hpow]; omega
/-- **`\label{cor:Cnum_codew}`**: `seedWindowCode (k + 1) (nextBalancedSeedFamily k P)` has
cardinality `2 ^ (2 ^ (k + 1) - (k + 1))`. -/
theorem cor_Cnum_codew {k : ℕ}
    {P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2))}
    (hP : IsBalancedSeedFamily k P) :
    Nat.card (seedWindowCode (k + 1) (nextBalancedSeedFamily k P)) =
      2 ^ (2 ^ (k + 1) - (k + 1)) := by
  rw [seedWindowCode_def, Nat.card_range_of_injective (lem_wordsCdistinct hP),
    Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_nextBalancedSeedFamily hP, Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  have h2k := two_mul_add_two_le_pow (by have := hP.1; omega)
  rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
private lemma nextFamily_struct {k : ℕ} {P : Finset (SeqPair k)}
    (hP : IsBalancedSeedFamily k P) : ∀ q ∈ nextBalancedSeedFamily k P, IsPairedSeq (k + 1) q := by
  intro q hq; obtain ⟨p, hp, V, hV, rfl⟩ := mem_nextBalancedSeedFamily.mp hq
  obtain ⟨X, X', _, _, hXX', hXlast, hp₁, hp₂⟩ := hP.2.2.1 p hp
  have h2k : 0 < 2 ^ k := by positivity
  have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  let Y : Fin (2 ^ (k + 1)) → ZMod 2 := fun j ↦ firstHalf X V ⟨j.val, by omega⟩
  let Y' : Fin (2 ^ (k + 1)) → ZMod 2 := fun j ↦ firstHalf X' V ⟨j.val, by omega⟩
  refine ⟨Y, Y', by dsimp [Y]; rw [firstHalf_apply_lt _ _ _ h2k]; exact hV.1,
    by dsimp [Y']; rw [firstHalf_apply_lt _ _ _ h2k]; exact hV.1, fun j hj ↦ ?_, ?_,
    by ext j; simp [doublePowPair_def, Y, hp₁], by ext j; simp [doublePowPair_def, Y', hp₂]⟩
  · simp only [Y, Y', firstHalf_def]; split_ifs with hlt; · rfl
    exact congrArg (· + V _) <| hXX' _ fun heq ↦ hj <| Fin.ext <| by
      have hv := congrArg Fin.val heq; dsimp at hv ⊢; omega
  · have hnot : ¬ (⟨2 ^ (k + 1) - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ :
        Fin (2 ^ (k + 1))).val < 2 ^ k := by dsimp; omega
    simp only [Y, Y', firstHalf_def, hnot, ↓reduceDIte]
    rw [show (⟨2 ^ (k + 1) - 1 - 2 ^ k, by omega⟩ : Fin (2 ^ k)) =
      ⟨2 ^ k - 1, Nat.sub_lt h2k zero_lt_one⟩ from Fin.ext (by dsimp; omega), hXlast]; ring
private lemma seedWindowCode_next_no_dist2 {k : ℕ} {P : Finset (SeqPair k)}
    (hP : IsBalancedSeedFamily k P) :
    ∀ w₁ ∈ seedWindowCode (k + 1) (nextBalancedSeedFamily k P),
      ∀ w₂ ∈ seedWindowCode (k + 1) (nextBalancedSeedFamily k P), hammingDist w₁ w₂ ≠ 2 := by
  rintro _ ⟨⟨⟨q₁, hq₁⟩, b₁, s₁⟩, rfl⟩ _ ⟨⟨⟨q₂, hq₂⟩, b₂, s₂⟩, rfl⟩ hdist2
  have hk1 : 1 ≤ k := by have := hP.1; omega
  obtain ⟨p₁, hp₁, V₁, _, hq₁_eq⟩ := mem_nextBalancedSeedFamily.mp hq₁
  obtain ⟨p₂, hp₂, V₂, _, hq₂_eq⟩ := mem_nextBalancedSeedFamily.mp hq₂
  set u₁ := seedWindowMap (k + 1) (nextBalancedSeedFamily k P) (⟨q₁, hq₁⟩, b₁, s₁)
  set u₂ := seedWindowMap (k + 1) (nextBalancedSeedFamily k P) (⟨q₂, hq₂⟩, b₂, s₂)
  have hLR : hammingDist (splitL u₁) (splitL u₂) + hammingDist (splitR u₁) (splitR u₂) = 2 :=
    (hdist_splitLR u₁ u₂).symm.trans hdist2
  have hxor_eq : splitL u₁ + splitR u₁ = splitL u₂ + splitR u₂ := by
    by_contra hne
    have hsum : (splitL u₁ + splitR u₁) + (splitL u₂ + splitR u₂) =
        (splitL u₁ + splitL u₂) + (splitR u₁ + splitR u₂) := by abel
    have hle : hammingDist (splitL u₁ + splitR u₁) (splitL u₂ + splitR u₂) ≤ 2 := by
      rw [hdist_add, hsum]
      exact (hammingNorm_add_le _ _).trans (by rw [← hdist_add, ← hdist_add]; omega)
    have hev : Even (hammingDist (splitL u₁ + splitR u₁) (splitL u₂ + splitR u₂)) := by
      rw [hdist_add, hsum, even_hnorm_add, ← hdist_add, ← hdist_add, ← Nat.even_add, hLR]
      exact even_two
    rw [seedWindowMap_next_xor hP hp₁ hq₁ hq₁_eq b₁ s₁,
      seedWindowMap_next_xor hP hp₂ hq₂ hq₂_eq b₂ s₂] at hle hev hne
    have h1 := hP.2.2.2.2.1.hammingDist_eq_one ⟨⟨_, rfl⟩, ⟨_, rfl⟩, hne, hle⟩
    rw [h1] at hev; exact Nat.not_even_one hev
  have hL1 : hammingDist (splitL u₁) (splitL u₂) = 1 := by
    have hL0 : splitL u₁ ≠ splitL u₂ := fun h ↦ by
      have hR : splitR u₁ = splitR u₂ := add_left_cancel (h ▸ hxor_eq); simp [h, hR] at hLR
    have hR0 : splitR u₁ ≠ splitR u₂ := fun h ↦ by
      have hL : splitL u₁ = splitL u₂ := add_right_cancel (h ▸ hxor_eq); simp [h, hL] at hLR
    have := hammingDist_pos.mpr hL0; have := hammingDist_pos.mpr hR0; omega
  obtain ⟨W₁, hW₁, W₂, hW₂, _, _, _, _, _, ⟨_, hd⟩ | ⟨_, hd⟩⟩ :=
    splitL_next_cases hP (⟨q₁, hq₁⟩, b₁, s₁) (⟨q₂, hq₂⟩, b₂, s₂) hxor_eq
  · obtain ⟨d, _⟩ := (even_hdist W₁ W₂).mpr (iff_of_true hW₁.2 hW₂.2)
    change hammingDist (splitL u₁) (splitL u₂) = _ at hd; omega
  · obtain ⟨d, _⟩ := (even_hdist W₁ W₂).mpr (iff_of_true hW₁.2 hW₂.2)
    obtain ⟨m, _⟩ : Even (2 ^ k) := by
      rw [← Nat.succ_pred_eq_of_pos hk1, pow_succ', Nat.pred_eq_sub_one]; exact even_two_mul _
    change hammingDist (splitL u₁) (splitL u₂) = _ at hd; omega
private lemma isExtZeroedPerf_half {r : ℕ} {C' : Set (Fin (2 ^ r) → ZMod 2)}
    (hno2 : ∀ w₁ ∈ C', ∀ w₂ ∈ C', hammingDist w₁ w₂ ≠ 2) {S : Set (Fin (2 ^ r) → ZMod 2)}
    (hSC : S ⊆ C') (hcS : Nat.card S = 2 ^ (2 ^ r - 1 - r)) {e : Fin (2 ^ r) → ZMod 2}
    (heS : e ∈ S) (hpar : ∀ x ∈ S, Even (hammingNorm x) ↔ Even (hammingNorm e)) :
    IsExtendedZeroedPerfect (translateCode e S) := by
  let _ := Classical.decEq (Fin (2 ^ r))
  have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hpos : 0 < Fintype.card (Fin (2 ^ r)) := by rw [Fintype.card_fin]; omega
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hpos
  refine ⟨j, ?_, isZeroedCode_translateCode_iff.mpr heS, fun x hx ↦ ?_⟩
  · rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]; refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hpne; refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      have hev : Even (hammingDist (e + x) (e + y)) := by
        rw [even_hdist]
        exact (hpar _ (mem_translateCode.mp hx)).trans (hpar _ (mem_translateCode.mp hy)).symm
      have hpos : 1 ≤ hammingDist (e + x) (e + y) :=
        hammingDist_pos.mpr fun h ↦ hpne ((add_left_cancel h) ▸ rfl)
      have hne2 := hno2 _ (hSC (mem_translateCode.mp hx)) _ (hSC (mem_translateCode.mp hy))
      have hs : hammingDist (e + x) (e + y) = hammingDist x y := by
        rw [hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]; congr 1; abel
      obtain ⟨t, ht⟩ := hev; have h4 : 4 ≤ hammingDist x y := by rw [← hs]; omega
      have hle := hammingDist_le_hammingDist_punctureWordAt_add_one j x y; dsimp only at hle
      rw [mem_hammingBall] at hz₁ hz₂
      have htri := hammingDist_triangle (punctureWordAt j x) z (punctureWordAt j y)
      rw [hammingDist_comm z (punctureWordAt j y)] at htri; omega
    · have hcj : Fintype.card ({j}ᶜ : Set (Fin (2 ^ r))) = 2 ^ r - 1 := by
        rw [Fintype.card_compl_set, Set.fintypeCard_eq_ncard, Set.ncard_singleton, Fintype.card_fin]
      have hvol : hammingBallVolume (Fintype.card (ZMod 2))
          (Fintype.card ({j}ᶜ : Set (Fin (2 ^ r)))) 1 = 2 ^ r := by
        rw [ZMod.card, hcj, hammingBallVolume_def, sum_range_succ, sum_range_one]
        simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_one_right, pow_one]; omega
      have hlt : r < 2 ^ r := Nat.lt_two_pow_self
      rw [natCard_punctureCodeAt_of_even (fun x hx ↦ by
          rw [← z2_cancel e x, even_hnorm_add]; exact (hpar _ (mem_translateCode.mp hx)).symm),
        natCard_translateCode, hcS, hvol, ZMod.card, hcj, ← pow_add,
        Nat.sub_add_cancel (by omega : r ≤ 2 ^ r - 1)]
  · rw [← z2_cancel e x, even_hnorm_add]; exact (hpar _ (mem_translateCode.mp hx)).symm
private lemma seedWindowMap_succ_even_iff {k : ℕ} {P' : Finset (SeqPair (k + 1))}
    (hstruct : ∀ q ∈ P', IsPairedSeq (k + 1) q) (idx : ↥P' × Bool × Fin (2 ^ (k + 2))) :
    Even (hammingNorm (seedWindowMap (k + 1) P' (idx.1, idx.2.1, idx.2.2 + 1))) ↔
      Odd (hammingNorm (seedWindowMap (k + 1) P' idx)) := by
  obtain ⟨Y, Y', _, _, _, _, hq1, hq2⟩ := hstruct idx.1.1 idx.1.2
  have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
  let Z := if idx.2.1 then Y else Y'
  have hZ : (if idx.2.1 then idx.1.1.1 else idx.1.1.2) = powSelfDualSeq (k + 1) Z := by
    dsimp [Z]; cases idx.2.1 <;> simp [hq1, hq2]
  have hrew (s : Fin (2 ^ (k + 2))) : seedWindowMap (k + 1) P' (idx.1, idx.2.1, s) =
      cyclicWindow (2 ^ (k + 1)) (2 * 2 ^ (k + 1)) (selfDualSeq Z)
        ⟨s.val % (2 * 2 ^ (k + 1)), Nat.mod_lt _ (by positivity)⟩ := by
    ext t; simp only [seedWindowMap_apply, cyclicWindow_apply, hZ, powSelfDualSeq_apply]
    exact congrArg (selfDualSeq Z) (Fin.ext (by
      dsimp; rw [Nat.mod_eq_of_lt (lt_of_lt_of_eq s.isLt hpow)]; congr 2))
  have h1lt : 1 < 2 ^ (k + 2) := Nat.one_lt_two_pow (by omega : k + 2 ≠ 0)
  rw [hrew (idx.2.2 + 1), hrew idx.2.2, show (⟨(idx.2.2 + 1).val % (2 * 2 ^ (k + 1)),
      Nat.mod_lt _ (by positivity)⟩ : Fin (2 * 2 ^ (k + 1))) =
    ⟨(idx.2.2.val + 1) % (2 * 2 ^ (k + 1)), Nat.mod_lt _ (by positivity)⟩ from Fin.ext (by
      dsimp; rw [Fin.val_add, Fin.val_one' (2 ^ (k + 2)), Nat.mod_eq_of_lt h1lt,
        Nat.mod_mod_of_dvd _ (by rw [hpow])])]
  exact even_hammingNorm_cyclicWindow_succ_iff (by positivity : 0 < 2 ^ (k + 1))
    (isSelfDualSeq_selfDualSeq Z) idx.2.2.val
/-- **`\label{lem:C_covering1}`**: `seedWindowCode (k + 1) (nextBalancedSeedFamily k P)` is a
Type A NP1CC. -/
theorem lem_C_covering1 {k : ℕ}
    {P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2))}
    (hP : IsBalancedSeedFamily k P) :
    IsTypeA (seedWindowCode (k + 1) (nextBalancedSeedFamily k P)) := by
  classical
  let P' := nextBalancedSeedFamily k P; let C' := seedWindowCode (k + 1) P'
  have hC'_card : Nat.card C' = 2 ^ (2 ^ (k + 1) - (k + 1)) := cor_Cnum_codew hP
  have hP'_struct := nextFamily_struct hP; have hC'_no2 := seedWindowCode_next_no_dist2 hP
  let C'_e : Set (Fin (2 ^ (k + 1)) → ZMod 2) := {w ∈ C' | Even (hammingNorm w)}
  let C'_o : Set (Fin (2 ^ (k + 1)) → ZMod 2) := {w ∈ C' | Odd (hammingNorm w)}
  have hunion : C' = C'_e ∪ C'_o := by
    ext w; exact ⟨fun hw ↦ (Nat.even_or_odd _).imp (fun h ↦ ⟨hw, h⟩) (fun h ↦ ⟨hw, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint C'_e C'_o :=
    Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ (Nat.not_even_iff_odd.mpr hw₂.2) hw₁.2
  let stepE : ↥P' × Bool × Fin (2 ^ (k + 2)) ≃ ↥P' × Bool × Fin (2 ^ (k + 2)) :=
    { toFun := fun i ↦ (i.1, i.2.1, i.2.2 + 1), invFun := fun i ↦ (i.1, i.2.1, i.2.2 - 1)
      left_inv := fun i ↦ Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right _ 1))
      right_inv := fun i ↦ Prod.ext rfl (Prod.ext rfl (sub_add_cancel _ 1)) }
  have hflip (i) : Even (hammingNorm (seedWindowMap (k + 1) P' (stepE i))) ↔
      Odd (hammingNorm (seedWindowMap (k + 1) P' i)) := seedWindowMap_succ_even_iff hP'_struct i
  have hcard_eq : Nat.card C'_e = Nat.card C'_o := by
    let f := seedWindowMap (k + 1) P'
    have himg (p : (Fin (2 ^ (k + 1)) → ZMod 2) → Prop) :
        Nat.card ↥{w ∈ C' | p w} = Nat.card ↥{i | p (f i)} := by
      rw [← Nat.card_image_of_injective (lem_wordsCdistinct hP) {i | p (f i)}]
      refine congrArg (fun S : Set _ ↦ Nat.card ↥S) ?_; ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq, C', seedWindowCode_def, Set.mem_range, f]
      exact ⟨fun ⟨⟨i, hi⟩, hp⟩ ↦ ⟨i, hi ▸ hp, hi⟩, fun ⟨i, hp, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ hp⟩⟩
    rw [himg (fun w ↦ Even (hammingNorm w)), himg (fun w ↦ Odd (hammingNorm w))]
    exact Nat.card_congr
      { toFun := fun i ↦ ⟨stepE.symm i.1, (hflip (stepE.symm i.1)).mp (by
          have hi := i.2; rw [← stepE.apply_symm_apply i.1] at hi; exact hi)⟩
        invFun := fun j ↦ ⟨stepE j.1, (hflip j.1).mpr j.2⟩
        left_inv := fun _ ↦ Subtype.ext (stepE.apply_symm_apply _)
        right_inv := fun _ ↦ Subtype.ext (stepE.symm_apply_apply _) }
  have hcard_sum : Nat.card C' = Nat.card C'_e + Nat.card C'_o := by
    have hto : C'.toFinset = C'_e.toFinset ∪ C'_o.toFinset := by ext x; simp [hunion]
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, hto,
      Finset.card_union_of_disjoint (Set.disjoint_toFinset.mpr hdisj),
      Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have hlt : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have hpow : 2 * 2 ^ (2 ^ (k + 1) - 1 - (k + 1)) = 2 ^ (2 ^ (k + 1) - (k + 1)) := by
    rw [← pow_succ', show 2 ^ (k + 1) - 1 - (k + 1) + 1 = 2 ^ (k + 1) - (k + 1) by omega]
  have hcard_e : Nat.card C'_e = 2 ^ (2 ^ (k + 1) - 1 - (k + 1)) := by omega
  have hcard_o : Nat.card C'_o = 2 ^ (2 ^ (k + 1) - 1 - (k + 1)) := by omega
  obtain ⟨e₀, he₀⟩ := ne_of_card_pow hcard_e; obtain ⟨e₁, he₁⟩ := ne_of_card_pow hcard_o
  have hE₁ := isExtZeroedPerf_half hC'_no2 (S := C'_e) (fun _ h ↦ h.1) hcard_e he₀
    fun x hx ↦ iff_of_true hx.2 he₀.2
  have hE₂ := isExtZeroedPerf_half hC'_no2 (S := C'_o) (fun _ h ↦ h.1) hcard_o he₁ fun x hx ↦
    iff_of_false (Nat.not_even_iff_odd.mpr hx.2) (Nat.not_even_iff_odd.mpr he₁.2)
  have hodd12 : Odd (hammingNorm (e₀ + e₁)) := by
    rw [← Nat.not_even_iff_odd, even_hnorm_add]
    exact fun heq ↦ (Nat.not_even_iff_odd.mpr he₁.2) (heq.mp he₀.2)
  have hmain :=
    (thm_typeA_twoEx (by omega : 1 ≤ k + 1) (Fintype.card_fin _) (translateCode e₀ C')).mpr
      ⟨translateCode e₀ C'_e, translateCode (e₀ + e₁) (translateCode e₁ C'_o), hE₁,
        ⟨translateCode e₁ C'_o, hE₂, e₀ + e₁, hodd12, rfl⟩, by
          ext x; simp only [mem_translateCode, hunion, Set.mem_union]
          rw [add_comm e₀ e₁, add_assoc, z2_cancel]⟩
  exact (isTypeA_translateCode_iff e₀ C').mp hmain.2
private lemma partner_of_last {k : ℕ} {P' : Finset (SeqPair (k + 1))}
    (hstruct : ∀ q ∈ P', IsPairedSeq (k + 1) q)
    (hinj : Function.Injective (seedWindowMap (k + 1) P'))
    (q : ↥P') (γ : Fin (2 ^ (k + 1))) (b : Bool) (s : Fin (2 ^ (k + 2))) :
    IsTypeIPair (seedWindowCode (k + 1) P')
      (seedWindowMap (k + 1) P' (q, b, s)) (seedWindowMap (k + 1) P' (q, !b, s)) ∧
    ((seedWindowMap (k + 1) P' (q, b, s) γ ≠ seedWindowMap (k + 1) P' (q, !b, s) γ) ↔
      (s.val + γ.val) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1) := by
  obtain ⟨Y, Y', _, _, hYY', hYlast, hq₁, hq₂⟩ := hstruct q.1 q.2
  have h2k1 : 0 < 2 ^ (k + 1) := by positivity
  let diffIdx : Fin (2 ^ (k + 1)) := ⟨2 ^ (k + 1) - 1, Nat.sub_lt h2k1 zero_lt_one⟩
  let u := seedWindowMap (k + 1) P' (q, b, s); let v := seedWindowMap (k + 1) P' (q, !b, s)
  have hne : u ≠ v := fun h ↦ by
    have hb : b = !b := congrArg (fun x ↦ x.2.1) (hinj h); cases b <;> cases hb
  have hcoord (j : Fin (2 ^ (k + 1))) :
      u j ≠ v j ↔ (s.val + j.val) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := by
    have hev : q.1.1 ⟨(s.val + j.val) % 2 ^ (k + 2), Nat.mod_lt _ (by positivity)⟩ +
        q.1.2 ⟨(s.val + j.val) % 2 ^ (k + 2), Nat.mod_lt _ (by positivity)⟩ =
        Y ⟨(s.val + j.val) % 2 ^ (k + 1), Nat.mod_lt _ h2k1⟩ +
        Y' ⟨(s.val + j.val) % 2 ^ (k + 1), Nat.mod_lt _ h2k1⟩ := by
      rw [hq₁, hq₂, powSelfDualSeq_mod, powSelfDualSeq_mod]
      exact (by decide : ∀ y1 y2 c : ZMod 2, (y1 + c) + (y2 + c) = y1 + y2) _ _ _
    have huv : u j + v j = Y ⟨(s.val + j.val) % 2 ^ (k + 1), Nat.mod_lt _ h2k1⟩ +
        Y' ⟨(s.val + j.val) % 2 ^ (k + 1), Nat.mod_lt _ h2k1⟩ := by
      cases b
      · simp only [u, v, seedWindowMap_apply, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        rwa [add_comm] at hev
      · simp only [u, v, seedWindowMap_apply, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact hev
    rw [z2_ne1, huv]
    by_cases hlast :
        (⟨(s.val + j.val) % 2 ^ (k + 1), Nat.mod_lt _ h2k1⟩ : Fin (2 ^ (k + 1))) = diffIdx
    · rw [hlast, hYlast, ← add_assoc, z2_self, zero_add]
      exact ⟨fun _ ↦ congrArg Fin.val hlast, fun _ ↦ rfl⟩
    · rw [hYY' _ hlast, z2_self]
      exact ⟨fun h0 ↦ absurd h0 (by decide), fun h ↦ absurd (Fin.ext h) hlast⟩
  have hdist1 : hammingDist u v = 1 := by
    rw [hammingDist, show (Finset.univ.filter fun j : Fin (2 ^ (k + 1)) ↦ u j ≠ v j) =
        {(shiftEquiv h2k1 s.val).symm diffIdx} from by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact (hcoord j).trans (mod_sub1_iff h2k1 s.val j), Finset.card_singleton]
  exact ⟨⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩, hne, by rw [hdist1]; decide⟩, hdist1⟩, hcoord γ⟩
/-- **`\label{lem:balanced_code}`**: `nextBalancedSeedFamily k P` is a balanced seed family at
log-length `k + 1`. -/
theorem lem_balanced_code {k : ℕ}
    {P : Finset ((Fin (2 ^ (k + 1)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2))}
    (hP : IsBalancedSeedFamily k P) :
    IsBalancedSeedFamily (k + 1) (nextBalancedSeedFamily k P) := by
  classical
  let P' := nextBalancedSeedFamily k P; let C' := seedWindowCode (k + 1) P'
  have hk1 : 3 ≤ k + 1 := by have := hP.1; omega
  have hcard := card_nextBalancedSeedFamily hP; have hstruct := nextFamily_struct hP
  have hinj := lem_wordsCdistinct hP; have hTypeA := lem_C_covering1 hP
  refine ⟨hk1, hcard, hstruct, hinj, hTypeA, 2 ^ (2 ^ (k + 1) - 2 * (k + 1) - 1), fun γ ↦ ?_⟩
  have h2k1 : 0 < 2 ^ (k + 1) := by positivity
  let S := (Set.toFinite C').toFinset.filter fun w ↦
    hammingDist w (partner C' w) = 1 ∧ w γ ≠ partner C' w γ
  have htwo : 2 * typeIPairDisagreeCount C' γ = S.card :=
    two_mul_typeIPairDisagreeCount hTypeA.isNP1CC γ
  let rem := ((shiftEquiv h2k1 γ.val).symm ⟨2 ^ (k + 1) - 1, Nat.sub_lt h2k1 zero_lt_one⟩).val
  have hrem_lt : rem < 2 ^ (k + 1) := Fin.isLt _
  let φ : ↥P' × Bool × Bool → Fin (2 ^ (k + 2)) := fun ⟨_, _, high⟩ ↦
    ⟨rem + if high then 2 ^ (k + 1) else 0, by
      rw [show 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) by ring]; split_ifs <;> omega⟩
  have hφ_mod (x : ↥P' × Bool × Bool) : ((φ x).val + γ.val) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := by
    rcases x with ⟨q, b, high⟩
    rw [show ((φ (q, b, high)).val + γ.val) % 2 ^ (k + 1) = (γ.val + rem) % 2 ^ (k + 1) from by
      dsimp [φ]; cases high <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero]
      · rw [add_comm rem γ.val]
      · rw [add_right_comm, Nat.add_mod_right, add_comm rem γ.val]]
    exact (mod_sub1_iff h2k1 γ.val _).mpr rfl
  let g : ↥P' × Bool × Bool → (Fin (2 ^ (k + 1)) → ZMod 2) :=
    fun x ↦ seedWindowMap (k + 1) P' (x.1, x.2.1, φ x)
  have hg_inj : Function.Injective g := fun ⟨q₁, b₁, h₁⟩ ⟨q₂, b₂, h₂⟩ heq ↦ by
    have hidx := hinj heq
    have hs : (φ (q₁, b₁, h₁)).val = (φ (q₂, b₂, h₂)).val := congrArg (fun z ↦ z.2.2.val) hidx
    have hh : h₁ = h₂ := by dsimp [φ] at hs; cases h₁ <;> cases h₂ <;> simp_all
    obtain rfl : q₁ = q₂ := congrArg Prod.fst hidx
    obtain rfl : b₁ = b₂ := congrArg (fun z ↦ z.2.1) hidx; subst hh; rfl
  have hp_eq (q : ↥P') (b : Bool) (s : Fin (2 ^ (k + 2))) :
      partner C' (seedWindowMap (k + 1) P' (q, b, s)) = seedWindowMap (k + 1) P' (q, !b, s) :=
    let ⟨hI, _⟩ := partner_of_last hstruct hinj q γ b s
    ((isPartner_iff_eq_partner hTypeA.isNP1CC hI.1.1).mp hI.1).symm
  have hS_eq : S = Finset.univ.image g := by
    ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hw ↦ ?_, fun ⟨⟨q, b, high⟩, hx⟩ ↦ hx ▸ by
      obtain ⟨hI, hdis⟩ := partner_of_last hstruct hinj q γ b (φ (q, b, high))
      rw [Finset.mem_filter, (Set.toFinite C').mem_toFinset]
      exact ⟨⟨_, rfl⟩, (hp_eq q b _).symm ▸ hI.2,
        (hp_eq q b _).symm ▸ hdis.mpr (hφ_mod (q, b, high))⟩⟩
    rw [Finset.mem_filter, (Set.toFinite C').mem_toFinset] at hw; obtain ⟨⟨q, b, s⟩, rfl⟩ := hw.1
    obtain ⟨_, hdis⟩ := partner_of_last hstruct hinj q γ b s
    have hrem_eq : s.val % 2 ^ (k + 1) = rem := congrArg Fin.val ((mod_sub1_iff h2k1 γ.val
      ⟨s.val % 2 ^ (k + 1), Nat.mod_lt _ h2k1⟩).mp <| by
        dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_comm γ.val s.val]
        exact hdis.mp (hp_eq q b s ▸ hw.2.2))
    have hs_lt : s.val < 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [show 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 2) by ring]; exact s.isLt
    refine ⟨(q, b, decide (2 ^ (k + 1) ≤ s.val)), congrArg (seedWindowMap (k + 1) P')
      (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))⟩
    dsimp [φ]; split_ifs with hge <;> simp only [decide_eq_true_eq] at hge
    · have hmod := Nat.mod_eq_sub_mod hge
      rw [Nat.mod_eq_of_lt (by omega : s.val - 2 ^ (k + 1) < 2 ^ (k + 1))] at hmod; omega
    · rw [← hrem_eq, Nat.mod_eq_of_lt (by omega), add_zero]
  have hS_card : S.card = 4 * P'.card := by
    rw [hS_eq, Finset.card_image_of_injOn (fun x _ y _ h ↦ hg_inj h), Finset.card_univ,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]; ring
  rw [hS_card, hcard] at htwo
  have h2k1_lt : 2 * (k + 1) < 2 ^ (k + 1) := by have := two_mul_add_two_le_pow hk1; omega
  have hpow_rhs : 4 * 2 ^ (2 ^ (k + 1) - 2 * (k + 1) - 2) =
      2 * 2 ^ (2 ^ (k + 1) - 2 * (k + 1) - 1) := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_assoc, ← pow_succ',
      show 2 ^ (k + 1) - 2 * (k + 1) - 2 + 1 = 2 ^ (k + 1) - 2 * (k + 1) - 1 by omega]
  rw [hpow_rhs] at htwo; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) htwo
end SeedRecursion

end Papers.arxiv_2405_00258
