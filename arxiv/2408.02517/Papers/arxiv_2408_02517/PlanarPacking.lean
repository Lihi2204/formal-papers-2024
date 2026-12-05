module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Miranda, "Cobordism of domes over
   curves", arXiv:2408.02517, https://arxiv.org/abs/2408.02517, DOI:
   https://doi.org/10.1090/proc/17333. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02517/README.md.
-/

public import Papers.arxiv_2408_02517.Defs

/-!
# Adjacent Transpositions and 2D Steinitz Rearrangement

This module formalizes the permutation adjacent-transposition decomposition and the
two-dimensional Steinitz rearrangement theorem with strict bound $2$ used in Section 2 of Robert
Miranda's *Cobordism of Domes Over Curves* (arXiv:2408.02517).

## Main declarations

* Adjacent transpositions on `Fin n`: `AdjSwapIdx`, `adjSwap`, `adjSwapProd`,
  `adjSwapProd_append`, `exists_adjSwapProd_eq`.
* Two-dimensional Steinitz rearrangement: `steinitz_rearrangement_twoD`.

## Source correspondence

Corresponds to `dome-cobordism.tex`:
* Section 2 (`lines 154–161`): two-dimensional Steinitz rearrangement
  bound with constant $2$ and adjacent-transposition factorization of permutations in $S_n$.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_02517

open scoped InnerProductSpace

/-! ### 1. Adjacent-Transposition Decomposition of Permutations -/

section AdjSwaps

/-- Valid index `i : Fin n` with `i + 1 < n` for an adjacent transposition on `Fin n`. -/
abbrev AdjSwapIdx (n : ℕ) : Type := {i : Fin n // i.1 + 1 < n}

/-- The adjacent transposition `(i, i + 1)` on `Fin n`. -/
def adjSwap {n : ℕ} (s : AdjSwapIdx n) : Equiv.Perm (Fin n) :=
  Equiv.swap s.1 ⟨s.1.1 + 1, s.2⟩

/-- Product of a list of adjacent transpositions in `Equiv.Perm (Fin n)`. -/
def adjSwapProd {n : ℕ} : List (AdjSwapIdx n) → Equiv.Perm (Fin n)
  | [] => 1
  | s :: L => adjSwap s * adjSwapProd L

@[simp, grind =] theorem adjSwapProd_nil (n : ℕ) : adjSwapProd ([] : List (AdjSwapIdx n)) = 1 := rfl

@[simp, grind =] theorem adjSwapProd_cons {n : ℕ} (s : AdjSwapIdx n) (L : List (AdjSwapIdx n)) :
    adjSwapProd (s :: L) = adjSwap s * adjSwapProd L := rfl

theorem adjSwapProd_append {n : ℕ} (L₁ L₂ : List (AdjSwapIdx n)) :
    adjSwapProd (L₁ ++ L₂) = adjSwapProd L₁ * adjSwapProd L₂ := by
  induction L₁ with
  | nil => simp
  | cons s L₁ ih => simp [ih, mul_assoc]

@[simp, grind =] theorem adjSwap_mul_self {n : ℕ} (s : AdjSwapIdx n) :
    adjSwap s * adjSwap s = 1 := Equiv.swap_mul_self _ _

private def invSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1

private theorem card_lt_pairs (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card = Nat.choose n 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2)) =
        ((Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2)).image
          (fun p ↦ (Fin.castSucc p.1, Fin.castSucc p.2))) ∪
        ((Finset.univ : Finset (Fin m)).image (fun i ↦ (Fin.castSucc i, Fin.last m))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
        Prod.exists, Prod.mk.injEq]
      constructor
      · intro hab
        induction b using Fin.lastCases with
        | last =>
          right
          induction a using Fin.lastCases with
          | last => exact (lt_irrefl _ hab).elim
          | cast i => exact ⟨i, rfl, rfl⟩
        | cast j =>
          left
          induction a using Fin.lastCases with
          | last => exact (not_lt_of_ge (Fin.le_last _) hab).elim
          | cast i => exact ⟨i, j, Fin.castSucc_lt_castSucc_iff.mp hab, rfl, rfl⟩
      · rintro (⟨i, j, hij, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
        · exact Fin.castSucc_lt_castSucc_iff.mpr hij
        · exact Fin.castSucc_lt_last i
    have hdisj : Disjoint
        ((Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2)).image
          (fun p ↦ (Fin.castSucc p.1, Fin.castSucc p.2)))
        ((Finset.univ : Finset (Fin m)).image (fun i ↦ (Fin.castSucc i, Fin.last m))) := by
      rw [Finset.disjoint_left]
      rintro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨⟨i, j⟩, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨k, _, hEq⟩
      exact Fin.castSucc_ne_last j (Prod.mk.inj hEq).2.symm
    have hinj₁ : Function.Injective
        (fun p : Fin m × Fin m ↦ (Fin.castSucc p.1, Fin.castSucc p.2)) := fun _ _ h ↦
      Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1)
        (Fin.castSucc_injective _ (Prod.mk.inj h).2)
    have hinj₂ : Function.Injective (fun i : Fin m ↦ (Fin.castSucc i, Fin.last m)) := fun _ _ h ↦
      Fin.castSucc_injective _ (Prod.mk.inj h).1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj₁,
      Finset.card_image_of_injective _ hinj₂, Finset.card_univ, Fintype.card_fin, ih,
      Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

private theorem mem_invSet_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ invSet σ ↔ p.1 < p.2 ∧ σ p.2 < σ p.1 := by
  simp [invSet]

private theorem card_invSet_le_choose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (invSet σ).card ≤ Nat.choose n 2 := by
  calc (invSet σ).card
      ≤ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card :=
        Finset.card_le_card fun p hp ↦ by
          rw [mem_invSet_iff] at hp; simp [hp.1]
    _ = Nat.choose n 2 := card_lt_pairs n

private theorem exists_adj_inversion {n : ℕ} (σ : Equiv.Perm (Fin n)) (hne : (invSet σ).Nonempty) :
    ∃ s : AdjSwapIdx n, σ ⟨s.1.1 + 1, s.2⟩ < σ s.1 := by
  by_contra hall
  push Not at hall
  have hmono : ∀ (d : ℕ) (a : Fin n) (ha : a.1 + d < n), σ a ≤ σ ⟨a.1 + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro a ha; simp
    | succ d ih =>
      intro a ha
      have ha1 : a.1 + d < n := by omega
      have hstep := hall ⟨⟨a.1 + d, ha1⟩, ha⟩
      exact (ih a ha1).trans hstep
  rcases hne with ⟨⟨a, b⟩, hab⟩
  rw [mem_invSet_iff] at hab
  have hab1 : a.1 < b.1 := hab.1
  have hd : a.1 + (b.1 - a.1) < n := by have := b.2; omega
  have hle := hmono (b.1 - a.1) a hd
  have hb : (⟨a.1 + (b.1 - a.1), hd⟩ : Fin n) = b := by ext; dsimp only; omega
  rw [hb] at hle
  exact not_lt_of_ge hle hab.2

private theorem adjSwap_lt_iff {n : ℕ} (s : AdjSwapIdx n) (a b : Fin n)
    (h₁ : ¬(a = s.1 ∧ b = ⟨s.1.1 + 1, s.2⟩))
    (h₂ : ¬(a = ⟨s.1.1 + 1, s.2⟩ ∧ b = s.1)) :
    adjSwap s a < adjSwap s b ↔ a < b := by
  let i : Fin n := s.1
  let j : Fin n := ⟨s.1.1 + 1, s.2⟩
  change Equiv.swap i j a < Equiv.swap i j b ↔ a < b
  have hj : j.1 = i.1 + 1 := rfl
  by_cases hai : a = i
  · subst hai; rw [Equiv.swap_apply_left]
    have hbj : b ≠ j := fun h ↦ h₁ ⟨rfl, h⟩
    by_cases hbi : b = i
    · subst hbi; rw [Equiv.swap_apply_left]; simp
    · rw [Equiv.swap_apply_of_ne_of_ne hbi hbj]
      have hb_ne_j : b.1 ≠ i.1 + 1 := fun h ↦ hbj (Fin.ext h)
      have hb_ne_i : b.1 ≠ i.1 := fun h ↦ hbi (Fin.ext h)
      simp only [Fin.lt_def, hj]; omega
  · by_cases haj : a = j
    · subst haj; rw [Equiv.swap_apply_right]
      have hbi : b ≠ i := fun h ↦ h₂ ⟨rfl, h⟩
      by_cases hbj : b = j
      · subst hbj; rw [Equiv.swap_apply_right]; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hbi hbj]
        have hb_ne_j : b.1 ≠ i.1 + 1 := fun h ↦ hbj (Fin.ext h)
        have hb_ne_i : b.1 ≠ i.1 := fun h ↦ hbi (Fin.ext h)
        simp only [Fin.lt_def, hj]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
      by_cases hbi : b = i
      · subst hbi; rw [Equiv.swap_apply_left]
        have ha_ne_j : a.1 ≠ i.1 + 1 := fun h ↦ haj (Fin.ext h)
        have ha_ne_i : a.1 ≠ i.1 := fun h ↦ hai (Fin.ext h)
        simp only [Fin.lt_def, hj]; omega
      · by_cases hbj : b = j
        · subst hbj; rw [Equiv.swap_apply_right]
          have ha_ne_j : a.1 ≠ i.1 + 1 := fun h ↦ haj (Fin.ext h)
          have ha_ne_i : a.1 ≠ i.1 := fun h ↦ hai (Fin.ext h)
          simp only [Fin.lt_def, hj]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hbi hbj]

private theorem invSet_mul_adjSwap {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : AdjSwapIdx n)
    (hinv : σ ⟨s.1.1 + 1, s.2⟩ < σ s.1) :
    invSet (σ * adjSwap s) =
      ((invSet σ).erase (s.1, ⟨s.1.1 + 1, s.2⟩)).image
        (fun p ↦ (adjSwap s p.1, adjSwap s p.2)) := by
  let i : Fin n := s.1
  let j : Fin n := ⟨s.1.1 + 1, s.2⟩
  let τ : Equiv.Perm (Fin n) := adjSwap s
  have hij : i < j := Nat.lt_succ_self i.1
  have hτ_inv : ∀ x, τ (τ x) = x := fun x ↦ Equiv.swap_apply_self i j x
  ext ⟨a, b⟩
  simp only [mem_invSet_iff, Finset.mem_image, Finset.mem_erase, ne_eq, Prod.mk.injEq,
    Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · rintro ⟨hab, hσ⟩
    have hne_ji : ¬(a = j ∧ b = i) := by
      rintro ⟨rfl, rfl⟩; exact lt_asymm hij hab
    have hne_ij : ¬(a = i ∧ b = j) := by
      rintro ⟨rfl, rfl⟩
      have h1 : τ i = j := Equiv.swap_apply_left i j
      have h2 : τ j = i := Equiv.swap_apply_right i j
      rw [h1, h2] at hσ; exact lt_asymm hinv hσ
    refine ⟨(τ a, τ b), ⟨?_, (adjSwap_lt_iff s a b hne_ij hne_ji).mpr hab, hσ⟩,
      hτ_inv a, hτ_inv b⟩
    intro hEq
    obtain ⟨ha, hb⟩ := Prod.mk.inj hEq
    apply hne_ji
    exact ⟨by rw [← hτ_inv a, ha]; exact Equiv.swap_apply_left i j,
      by rw [← hτ_inv b, hb]; exact Equiv.swap_apply_right i j⟩
  · rintro ⟨⟨x, y⟩, ⟨hne_ij, hxy, hσxy⟩, rfl, rfl⟩
    have hne_ji : ¬(x = j ∧ y = i) := by
      rintro ⟨rfl, rfl⟩; exact lt_asymm hij hxy
    refine ⟨(adjSwap_lt_iff s x y (fun h ↦ hne_ij (Prod.ext h.1 h.2)) hne_ji).mpr hxy, ?_⟩
    change σ (τ (τ y)) < σ (τ (τ x))
    rw [hτ_inv y, hτ_inv x]
    exact hσxy

private theorem strictMono_perm_eq_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (hmono : StrictMono σ) :
    σ = 1 := by
  have hle : ∀ x : Fin n, x ≤ σ x := hmono.id_le
  have hsum : ∑ x : Fin n, (x : ℕ) = ∑ x : Fin n, (σ x : ℕ) :=
    (Fintype.sum_bijective σ σ.bijective _ _ fun _ ↦ rfl).symm
  have heq : ∀ x : Fin n, (x : ℕ) = (σ x : ℕ) := by
    by_contra hne
    push Not at hne
    rcases hne with ⟨x₀, hx₀⟩
    have hlt₀ : (x₀ : ℕ) < (σ x₀ : ℕ) := lt_of_le_of_ne (hle x₀) hx₀
    have hsum_lt : ∑ x : Fin n, (x : ℕ) < ∑ x : Fin n, (σ x : ℕ) :=
      Finset.sum_lt_sum (fun x _ ↦ hle x) ⟨x₀, Finset.mem_univ x₀, hlt₀⟩
    exact ne_of_lt hsum_lt hsum
  ext x; exact (heq x).symm

/-- Every permutation `σ : Equiv.Perm (Fin n)` decomposes as a product of at most `Nat.choose n 2`
adjacent transpositions. -/
theorem exists_adjSwapProd_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ L : List (AdjSwapIdx n), L.length ≤ Nat.choose n 2 ∧ adjSwapProd L = σ := by
  suffices h : ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)), (invSet σ).card = k →
      ∃ L : List (AdjSwapIdx n), L.length ≤ k ∧ adjSwapProd L = σ by
    obtain ⟨L, hlen, hprod⟩ := h (invSet σ).card σ rfl
    exact ⟨L, hlen.trans (card_invSet_le_choose σ), hprod⟩
  intro k
  induction k with
  | zero =>
    intro σ hk
    refine ⟨[], le_rfl, ?_⟩
    rw [adjSwapProd_nil]
    have hempty : invSet σ = ∅ := Finset.card_eq_zero.mp hk
    have hmono : StrictMono σ := by
      intro x y hxy
      by_contra hle
      have hmem : (x, y) ∈ invSet σ := by
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hxy, lt_of_le_of_ne (not_lt.mp hle) (σ.injective.ne (ne_of_gt hxy))⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    exact (strictMono_perm_eq_one σ hmono).symm
  | succ m ih =>
    intro σ hk
    have hne : (invSet σ).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s, hinv⟩ := exists_adj_inversion σ hne
    let σ' : Equiv.Perm (Fin n) := σ * adjSwap s
    have hmem : (s.1, ⟨s.1.1 + 1, s.2⟩) ∈ invSet σ := by
      simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Nat.lt_succ_self s.1.1, hinv⟩
    have hinj : Function.Injective (fun p : Fin n × Fin n ↦ (adjSwap s p.1, adjSwap s p.2)) :=
      fun _ _ h ↦ Prod.ext ((adjSwap s).injective (Prod.mk.inj h).1)
        ((adjSwap s).injective (Prod.mk.inj h).2)
    have hcard' : (invSet σ').card = m := by
      rw [invSet_mul_adjSwap σ s hinv, Finset.card_image_of_injective _ hinj,
        Finset.card_erase_of_mem hmem, hk]
      omega
    obtain ⟨L', hlen', hprod'⟩ := ih σ' hcard'
    refine ⟨L' ++ [s], ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · rw [adjSwapProd_append, hprod', adjSwapProd_cons, adjSwapProd_nil, mul_one,
        mul_assoc, adjSwap_mul_self, mul_one]

end AdjSwaps

/-! ### 2. Two-Dimensional Steinitz Rearrangement Lemma -/

section Steinitz

private abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

private theorem sum_filter_lt_eq_take {n : ℕ}
    (L : List (Fin n)) (u : Fin n → Vec2) (r : ℕ) (hr : r ≤ n) (hlen : L.length = n) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r), u L[j.1]) = ((L.take r).map u).sum := by
  induction r with
  | zero =>
    have hempty : Finset.univ.filter (fun j : Fin n ↦ j.1 < 0) = ∅ := by ext j; simp
    rw [hempty, Finset.sum_empty, List.take_zero, List.map_nil, List.sum_nil]
  | succ m ih =>
    have hm_lt : m < n := by omega
    let jm : Fin n := ⟨m, hm_lt⟩
    have hnotmem : jm ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 < m) := by simp [jm]
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 < m + 1) =
        insert jm (Finset.univ.filter (fun j : Fin n ↦ j.1 < m)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jm]
      constructor
      · intro h
        by_cases hjm : j.1 = m
        · exact Or.inl (Fin.ext hjm)
        · exact Or.inr (by omega)
      · rintro (rfl | h)
        · exact Nat.lt_succ_self m
        · omega
    have htake : L.take (m + 1) = L.take m ++ [L[m]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    rw [hfilt, Finset.sum_insert hnotmem, ih (by omega), htake, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, add_comm]

private theorem norm_sum_smul_lt_two_of_no_eq {n : ℕ} (A : Finset (Fin n)) (u : Fin n → Vec2)
    (hu_norm : ∀ i, ‖u i‖ = 1) (w : Fin n → ℝ)
    (hw_nonneg : ∀ i ∈ A, 0 ≤ w i) (hw_le1 : ∀ i ∈ A, w i ≤ 1)
    (hw_sum : ∑ i ∈ A, w i ≤ 2)
    (hno_eq : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 0 < w a → 0 < w b → u a ≠ u b) :
    ‖∑ i ∈ A, w i • u i‖ < 2 := by
  have htri : ‖∑ i ∈ A, w i • u i‖ ≤ ∑ i ∈ A, w i := by
    calc ‖∑ i ∈ A, w i • u i‖
        ≤ ∑ i ∈ A, ‖w i • u i‖ := norm_sum_le _ _
      _ = ∑ i ∈ A, w i := Finset.sum_congr rfl fun i hi ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg i hi), hu_norm i, mul_one]
  by_cases hlt : ∑ i ∈ A, w i < 2
  · exact lt_of_le_of_lt htri hlt
  · by_contra hge2
    have hex_a : ∃ a ∈ A, 0 < w a := by
      by_contra hno; push Not at hno
      have h0 : ∑ i ∈ A, w i ≤ 0 := Finset.sum_nonpos hno
      linarith
    rcases hex_a with ⟨a, haA, hwa⟩
    have hex_b : ∃ b ∈ A.erase a, 0 < w b := by
      by_contra hno; push Not at hno
      have h0 : ∑ i ∈ A.erase a, w i ≤ 0 := Finset.sum_nonpos hno
      have hsplit := Finset.add_sum_erase A w haA
      have hwa1 : w a ≤ 1 := hw_le1 a haA
      linarith
    rcases hex_b with ⟨b, hbA', hwb⟩
    have hbA : b ∈ A := Finset.mem_of_mem_erase hbA'
    have hba : b ≠ a := Finset.ne_of_mem_erase hbA'
    have huab : u a ≠ u b := hno_eq a haA b hbA hba.symm hwa hwb
    have hlt_ab : ‖w a • u a + w b • u b‖ < w a + w b := by
      have hsq_lt : ‖w a • u a + w b • u b‖ ^ 2 < (w a + w b) ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (le_of_lt hwa), abs_of_nonneg (le_of_lt hwb), hu_norm a, hu_norm b,
          inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
        have hinner_lt : ⟪u a, u b⟫_ℝ < 1 := by
          have hne_sub : u a - u b ≠ 0 := sub_ne_zero.mpr huab
          have hpos : 0 < ‖u a - u b‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne_sub)
          rw [norm_sub_sq_real, hu_norm a, hu_norm b] at hpos
          linarith
        nlinarith [mul_pos hwa hwb]
      nlinarith [norm_nonneg (w a • u a + w b • u b)]
    let B : Finset (Fin n) := (A.erase a).erase b
    have hsplitA : ∑ i ∈ A, w i • u i = (w a • u a + w b • u b) + ∑ i ∈ B, w i • u i := by
      have h1 := Finset.add_sum_erase A (fun i ↦ w i • u i) haA
      have h2 := Finset.add_sum_erase (A.erase a) (fun i ↦ w i • u i) hbA'
      dsimp [B]; rw [← h1, ← h2, add_assoc]
    have hsplit_w : ∑ i ∈ A, w i = (w a + w b) + ∑ i ∈ B, w i := by
      have h1 := Finset.add_sum_erase A w haA
      have h2 := Finset.add_sum_erase (A.erase a) w hbA'
      dsimp [B]; rw [← h1, ← h2, add_assoc]
    have hB_le : ‖∑ i ∈ B, w i • u i‖ ≤ ∑ i ∈ B, w i := by
      calc ‖∑ i ∈ B, w i • u i‖
          ≤ ∑ i ∈ B, ‖w i • u i‖ := norm_sum_le _ _
        _ = ∑ i ∈ B, w i := Finset.sum_congr rfl fun i hi ↦ by
            have hiA : i ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg i hiA), hu_norm i, mul_one]
    have htot_lt : ‖∑ i ∈ A, w i • u i‖ < ∑ i ∈ A, w i := by
      rw [hsplitA, hsplit_w]
      calc ‖(w a • u a + w b • u b) + ∑ i ∈ B, w i • u i‖
          ≤ ‖w a • u a + w b • u b‖ + ‖∑ i ∈ B, w i • u i‖ := norm_add_le _ _
        _ < (w a + w b) + ∑ i ∈ B, w i := by linarith
    linarith

private theorem exists_ker_vec2_sum {n : ℕ} (A : Finset (Fin n)) (hA : 4 ≤ A.card)
    (u : Fin n → Vec2) :
    ∃ δ : Fin n → ℝ, (∀ i ∉ A, δ i = 0) ∧ (∃ i ∈ A, δ i < 0) ∧
      (∑ i ∈ A, δ i • u i = 0) ∧ (∑ i ∈ A, δ i = 0) := by
  classical
  let L : (A → ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun f ↦
        ((∑ i : A, f i • u i.1).ofLp 0, (∑ i : A, f i • u i.1).ofLp 1, ∑ i : A, f i)
      map_add' := fun f g ↦ by
        ext <;> simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext <;> simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hfin_dom : Module.finrank ℝ (A → ℝ) = A.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hfin_cod : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by
    simp [Module.finrank_prod]
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    have hrk : Module.finrank ℝ (LinearMap.range L) ≤ 3 :=
      hfin_cod ▸ Submodule.finrank_le (LinearMap.range L)
    omega
  obtain ⟨⟨f, hf_ker⟩, hf_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hf_ne' : f ≠ 0 := fun h ↦ hf_ne (Subtype.ext h)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf_ne'
  rw [LinearMap.mem_ker] at hf_ker
  have h0 : (∑ i : A, f i • u i.1).ofLp 0 = 0 := (Prod.mk.inj hf_ker).1
  have h1 : (∑ i : A, f i • u i.1).ofLp 1 = 0 := (Prod.mk.inj (Prod.mk.inj hf_ker).2).1
  have hsum_f : ∑ i : A, f i = 0 := (Prod.mk.inj (Prod.mk.inj hf_ker).2).2
  have hvec_f : ∑ i : A, f i • u i.1 = 0 := by
    ext k; fin_cases k
    · exact h0
    · exact h1
  have hvecA : ∑ x ∈ A, (if hx : x ∈ A then f ⟨x, hx⟩ else 0) • u x = ∑ i : A, f i • u i.1 := by
    rw [← Finset.sum_coe_sort A (fun x ↦ (if hx : x ∈ A then f ⟨x, hx⟩ else 0) • u x)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with h
      · rfl
      · exact (h i.2).elim
  have hsumA : ∑ x ∈ A, (if hx : x ∈ A then f ⟨x, hx⟩ else 0) = ∑ i : A, f i := by
    rw [← Finset.sum_coe_sort A (fun x ↦ if hx : x ∈ A then f ⟨x, hx⟩ else 0)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with h
      · rfl
      · exact (h i.2).elim
  by_cases hneg : ∃ i : A, f i < 0
  · obtain ⟨i₁, hi₁⟩ := hneg
    refine ⟨fun i ↦ if hi : i ∈ A then f ⟨i, hi⟩ else 0,
      fun i hi ↦ dite_eq_right_iff.mpr fun h ↦ (hi h).elim,
      ⟨i₁.1, i₁.2, by
        dsimp only
        split_ifs with h
        · exact hi₁
        · exact (h i₁.2).elim⟩,
      hvecA.trans hvec_f, hsumA.trans hsum_f⟩
  · push Not at hneg
    have hpos_i₀ : 0 < f i₀ := lt_of_le_of_ne (hneg i₀) (Ne.symm hi₀)
    refine ⟨fun i ↦ if hi : i ∈ A then -f ⟨i, hi⟩ else 0,
      fun i hi ↦ dite_eq_right_iff.mpr fun h ↦ (hi h).elim,
      ⟨i₀.1, i₀.2, by
        dsimp only
        split_ifs with h
        · exact neg_lt_zero.mpr hpos_i₀
        · exact (h i₀.2).elim⟩, ?_, ?_⟩
    · have hneg_vec : ∑ x ∈ A, (if hx : x ∈ A then -f ⟨x, hx⟩ else 0) • u x =
          -∑ x ∈ A, (if hx : x ∈ A then f ⟨x, hx⟩ else 0) • u x := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        split_ifs
        exact neg_smul _ _
      rw [hneg_vec, hvecA, hvec_f, neg_zero]
    · have hneg_sum : ∑ x ∈ A, (if hx : x ∈ A then -f ⟨x, hx⟩ else 0) =
          -∑ x ∈ A, (if hx : x ∈ A then f ⟨x, hx⟩ else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        split_ifs
        rfl
      rw [hneg_sum, hsumA, hsum_f, neg_zero]

private theorem move_weights_to_boundary {n : ℕ} (A : Finset (Fin n)) (w δ : Fin n → ℝ)
    (hw0 : ∀ i ∈ A, 0 ≤ w i) (hw1 : ∀ i ∈ A, w i ≤ 1)
    (hδ_neg : ∃ i ∈ A, δ i < 0) :
    ∃ (t : ℝ) (c : Fin n), 0 ≤ t ∧ c ∈ A ∧
      (∀ i ∈ A, 0 ≤ w i + t * δ i ∧ w i + t * δ i ≤ 1) ∧
      (w c + t * δ c = 0 ∨ w c + t * δ c = 1) := by
  classical
  let S_neg : Finset (Fin n) := A.filter (fun i ↦ δ i < 0)
  let S_pos : Finset (Fin n) := A.filter (fun i ↦ 0 < δ i)
  have hneg_ne : S_neg.Nonempty := by
    rcases hδ_neg with ⟨i, hiA, hδi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hiA, hδi⟩⟩
  let f_neg : Fin n → ℝ := fun i ↦ w i / (-δ i)
  let f_pos : Fin n → ℝ := fun i ↦ (1 - w i) / δ i
  obtain ⟨c₁, hc₁, hc₁_min⟩ := Finset.exists_min_image S_neg f_neg hneg_ne
  have hc₁A : c₁ ∈ A := (Finset.mem_filter.mp hc₁).1
  have hδc₁ : δ c₁ < 0 := (Finset.mem_filter.mp hc₁).2
  have ht₁_nonneg : 0 ≤ f_neg c₁ := div_nonneg (hw0 c₁ hc₁A) (by linarith)
  by_cases hpos_ne : S_pos.Nonempty
  · obtain ⟨c₂, hc₂, hc₂_min⟩ := Finset.exists_min_image S_pos f_pos hpos_ne
    have hc₂A : c₂ ∈ A := (Finset.mem_filter.mp hc₂).1
    have hδc₂ : 0 < δ c₂ := (Finset.mem_filter.mp hc₂).2
    have ht₂_nonneg : 0 ≤ f_pos c₂ := div_nonneg (by linarith [hw1 c₂ hc₂A]) (le_of_lt hδc₂)
    by_cases hle12 : f_neg c₁ ≤ f_pos c₂
    · refine ⟨f_neg c₁, c₁, ht₁_nonneg, hc₁A, fun i hiA ↦ ⟨?_, ?_⟩, Or.inl ?_⟩
      · by_cases hi_neg : δ i < 0
        · have hiS : i ∈ S_neg := Finset.mem_filter.mpr ⟨hiA, hi_neg⟩
          have hmul : f_neg c₁ * (-δ i) ≤ w i := (le_div_iff₀ (by linarith)).mp (hc₁_min i hiS)
          linarith
        · have : 0 ≤ δ i := not_lt.mp hi_neg
          nlinarith [hw0 i hiA]
      · by_cases hi_pos : 0 < δ i
        · have hiS : i ∈ S_pos := Finset.mem_filter.mpr ⟨hiA, hi_pos⟩
          have hle := le_trans hle12 (hc₂_min i hiS)
          have hmul : f_neg c₁ * δ i ≤ 1 - w i := (le_div_iff₀ hi_pos).mp hle
          linarith
        · have : δ i ≤ 0 := not_lt.mp hi_pos
          nlinarith [hw1 i hiA]
      · dsimp [f_neg]
        have h1 : w c₁ / (-δ c₁) * (-δ c₁) = w c₁ :=
          div_mul_cancel₀ _ (by linarith : -δ c₁ ≠ 0)
        linarith
    · refine ⟨f_pos c₂, c₂, ht₂_nonneg, hc₂A, fun i hiA ↦ ⟨?_, ?_⟩, Or.inr ?_⟩
      · by_cases hi_neg : δ i < 0
        · have hiS : i ∈ S_neg := Finset.mem_filter.mpr ⟨hiA, hi_neg⟩
          have hle : f_pos c₂ ≤ f_neg i := le_trans (le_of_not_ge hle12) (hc₁_min i hiS)
          have hmul : f_pos c₂ * (-δ i) ≤ w i := (le_div_iff₀ (by linarith)).mp hle
          linarith
        · have : 0 ≤ δ i := not_lt.mp hi_neg
          nlinarith [hw0 i hiA]
      · by_cases hi_pos : 0 < δ i
        · have hiS : i ∈ S_pos := Finset.mem_filter.mpr ⟨hiA, hi_pos⟩
          have hmul : f_pos c₂ * δ i ≤ 1 - w i := (le_div_iff₀ hi_pos).mp (hc₂_min i hiS)
          linarith
        · have : δ i ≤ 0 := not_lt.mp hi_pos
          nlinarith [hw1 i hiA]
      · dsimp [f_pos]
        have h1 : (1 - w c₂) / δ c₂ * δ c₂ = 1 - w c₂ :=
          div_mul_cancel₀ _ (ne_of_gt hδc₂)
        linarith
  · refine ⟨f_neg c₁, c₁, ht₁_nonneg, hc₁A, fun i hiA ↦ ⟨?_, ?_⟩, Or.inl ?_⟩
    · by_cases hi_neg : δ i < 0
      · have hiS : i ∈ S_neg := Finset.mem_filter.mpr ⟨hiA, hi_neg⟩
        have hmul : f_neg c₁ * (-δ i) ≤ w i := (le_div_iff₀ (by linarith)).mp (hc₁_min i hiS)
        linarith
      · have : 0 ≤ δ i := not_lt.mp hi_neg
        nlinarith [hw0 i hiA]
    · have hi_le0 : δ i ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact hpos_ne ⟨i, Finset.mem_filter.mpr ⟨hiA, hgt⟩⟩
      nlinarith [hw1 i hiA]
    · dsimp [f_neg]
      have h1 : w c₁ / (-δ c₁) * (-δ c₁) = w c₁ :=
        div_mul_cancel₀ _ (by linarith : -δ c₁ ≠ 0)
      linarith

private theorem exists_zero_weight_of_sum_eq_card_sub_three {n : ℕ} (A : Finset (Fin n))
    (hA4 : 4 ≤ A.card) (u : Fin n → Vec2) :
    ∀ (m : ℕ) (w : Fin n → ℝ),
      (A.filter (fun i ↦ 0 < w i ∧ w i < 1)).card = m →
      (∀ i ∈ A, 0 ≤ w i ∧ w i ≤ 1) →
      (∑ i ∈ A, w i • u i = 0) →
      (∑ i ∈ A, w i = (A.card : ℝ) - 3) →
      ∃ w' : Fin n → ℝ, (∃ c ∈ A, w' c = 0) ∧
        (∀ i ∈ A, 0 ≤ w' i ∧ w' i ≤ 1) ∧
        (∑ i ∈ A, w' i • u i = 0) ∧
        (∑ i ∈ A, w' i = (A.card : ℝ) - 3) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro w hm hw hw_vec hw_sum
    by_cases hzero : ∃ c ∈ A, w c = 0
    · exact ⟨w, hzero, hw, hw_vec, hw_sum⟩
    · push Not at hzero
      let Frac : Finset (Fin n) := A.filter (fun i ↦ 0 < w i ∧ w i < 1)
      let Ones : Finset (Fin n) := A.filter (fun i ↦ w i = 1)
      have hpart : Frac ∪ Ones = A ∧ Disjoint Frac Ones := by
        refine ⟨?_, Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by linarith [h1.2, h2]⟩
        ext i; simp only [Finset.mem_union, Frac, Ones, Finset.mem_filter]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hiA ↦ ?_⟩
        have hpos : 0 < w i := lt_of_le_of_ne (hw i hiA).1 (Ne.symm (hzero i hiA))
        rcases lt_or_eq_of_le (hw i hiA).2 with hlt | heq
        · exact Or.inl ⟨hiA, hpos, hlt⟩
        · exact Or.inr ⟨hiA, heq⟩
      have hcard_eq : Frac.card + Ones.card = A.card := by
        rw [← Finset.card_union_of_disjoint hpart.2, hpart.1]
      have hsum_split : ∑ i ∈ Frac, w i + (Ones.card : ℝ) = (A.card : ℝ) - 3 := by
        have h1 := Finset.sum_union hpart.2 (f := w)
        rw [hpart.1, hw_sum] at h1
        have hones : ∑ i ∈ Ones, w i = (Ones.card : ℝ) := by
          have : ∑ i ∈ Ones, w i = ∑ _i ∈ Ones, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
          rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
        linarith
      have hFrac4 : 4 ≤ Frac.card := by
        by_contra hlt4; push Not at hlt4
        have hOnes_ge : A.card - 3 ≤ Ones.card := by omega
        have hOnes_cast : (A.card : ℝ) - 3 ≤ (Ones.card : ℝ) := by
          have : ((A.card - 3 : ℕ) : ℝ) ≤ (Ones.card : ℝ) := by exact_mod_cast hOnes_ge
          rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at this; exact this
        have hFrac_ne : Frac.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hEmp
          have hFc0 : Frac.card = 0 := Finset.card_eq_zero.mpr hEmp
          have hOc : Ones.card = A.card := by have := hcard_eq; omega
          have hsum0 : ∑ i ∈ Frac, w i = 0 := by rw [hEmp, Finset.sum_empty]
          have hcast : (Ones.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hOc
          linarith
        have hFrac_pos : 0 < ∑ i ∈ Frac, w i :=
          Finset.sum_pos (fun i hi ↦ (Finset.mem_filter.mp hi).2.1) hFrac_ne
        linarith
      obtain ⟨δ, hδ_out, hδ_neg, hδ_vec, hδ_sum⟩ := exists_ker_vec2_sum Frac hFrac4 u
      obtain ⟨t, c, ht0, hcF, ht_bounds, hc_bd⟩ := move_weights_to_boundary Frac w δ
        (fun i hi ↦ le_of_lt (Finset.mem_filter.mp hi).2.1)
        (fun i hi ↦ le_of_lt (Finset.mem_filter.mp hi).2.2) hδ_neg
      let w₁ : Fin n → ℝ := fun i ↦ w i + t * δ i
      have hw₁_bounds : ∀ i ∈ A, 0 ≤ w₁ i ∧ w₁ i ≤ 1 := fun i hiA ↦ by
        by_cases hiF : i ∈ Frac
        · exact ht_bounds i hiF
        · simp [w₁, hδ_out i hiF, hw i hiA]
      have hw₁_vec : ∑ i ∈ A, w₁ i • u i = 0 := by
        have hsplit : ∑ i ∈ A, w₁ i • u i = ∑ i ∈ A, w i • u i + t • ∑ i ∈ A, δ i • u i := by
          simp only [w₁, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
        have hδA : ∑ i ∈ A, δ i • u i = 0 := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun i ↦ 0 < w i ∧ w i < 1) A)
            (fun i _ hiF ↦ by simp [hδ_out i hiF])]
          exact hδ_vec
        rw [hsplit, hw_vec, hδA, smul_zero, add_zero]
      have hw₁_sum : ∑ i ∈ A, w₁ i = (A.card : ℝ) - 3 := by
        have hsplit : ∑ i ∈ A, w₁ i = ∑ i ∈ A, w i + t * ∑ i ∈ A, δ i := by
          simp only [w₁, Finset.sum_add_distrib, Finset.mul_sum]
        have hδA : ∑ i ∈ A, δ i = 0 := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun i ↦ 0 < w i ∧ w i < 1) A)
            (fun i _ hiF ↦ hδ_out i hiF)]
          exact hδ_sum
        rw [hsplit, hw_sum, hδA, mul_zero, add_zero]
      have hsub : A.filter (fun i ↦ 0 < w₁ i ∧ w₁ i < 1) ⊆ Frac.erase c := by
        intro i hi
        have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
        have hi_lt : 0 < w₁ i ∧ w₁ i < 1 := (Finset.mem_filter.mp hi).2
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro heq; subst heq; rcases hc_bd with h0 | h1 <;> linarith [hi_lt.1, hi_lt.2]
        · by_contra hiF
          have hwi : w₁ i = w i := by simp [w₁, hδ_out i hiF]
          rw [hwi] at hi_lt
          have hmem : i ∈ Frac := Finset.mem_filter.mpr ⟨hiA, hi_lt⟩
          exact hiF hmem
      have hm_lt : (A.filter (fun i ↦ 0 < w₁ i ∧ w₁ i < 1)).card < m := by
        have hc_lt : (Frac.erase c).card < Frac.card := Finset.card_erase_lt_of_mem hcF
        have hle := Finset.card_le_card hsub
        change Frac.card = m at hm
        omega
      exact ih _ hm_lt w₁ rfl hw₁_bounds hw₁_vec hw₁_sum

private theorem step_drop_one_vertex {n : ℕ} (A : Finset (Fin n)) (hA4 : 4 ≤ A.card)
    (u : Fin n → Vec2) (w : Fin n → ℝ)
    (hw : ∀ i ∈ A, 0 ≤ w i ∧ w i ≤ 1) (hw_vec : ∑ i ∈ A, w i • u i = 0)
    (hw_sum : ∑ i ∈ A, w i = (A.card : ℝ) - 2) :
    ∃ (c : Fin n) (w_next : Fin n → ℝ), c ∈ A ∧
      (∀ i ∈ A.erase c, 0 ≤ w_next i ∧ w_next i ≤ 1) ∧
      (∑ i ∈ A.erase c, w_next i • u i = 0) ∧
      (∑ i ∈ A.erase c, w_next i = ((A.erase c).card : ℝ) - 2) := by
  let k : ℝ := (A.card : ℝ)
  have hk4 : 4 ≤ k := by dsimp [k]; exact_mod_cast hA4
  let r : ℝ := (k - 3) / (k - 2)
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  have hr_le1 : r ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let w₀ : Fin n → ℝ := fun i ↦ r * w i
  have hw₀ : ∀ i ∈ A, 0 ≤ w₀ i ∧ w₀ i ≤ 1 := fun i hiA ↦
    ⟨mul_nonneg (le_of_lt hr_pos) (hw i hiA).1, by nlinarith [(hw i hiA).1, (hw i hiA).2]⟩
  have hw₀_vec : ∑ i ∈ A, w₀ i • u i = 0 := by
    simp only [w₀, mul_smul, ← Finset.smul_sum, hw_vec, smul_zero]
  have hw₀_sum : ∑ i ∈ A, w₀ i = (A.card : ℝ) - 3 := by
    simp only [w₀, ← Finset.mul_sum, hw_sum]
    change ((k - 3) / (k - 2)) * (k - 2) = k - 3
    exact div_mul_cancel₀ _ (by linarith : k - 2 ≠ 0)
  obtain ⟨w', ⟨c, hcA, hc0⟩, hw', hw'_vec, hw'_sum⟩ :=
    exists_zero_weight_of_sum_eq_card_sub_three A hA4 u _ w₀ rfl hw₀ hw₀_vec hw₀_sum
  refine ⟨c, w', hcA, fun i hi ↦ hw' i (Finset.mem_of_mem_erase hi), ?_, ?_⟩
  · have hsplit := Finset.add_sum_erase A (fun i ↦ w' i • u i) hcA
    rw [hc0, zero_smul, zero_add] at hsplit
    exact hsplit.trans hw'_vec
  · have hsplit := Finset.add_sum_erase A w' hcA
    rw [hc0, zero_add] at hsplit
    rw [hsplit, hw'_sum, Finset.card_erase_of_mem hcA, Nat.cast_sub (by omega), Nat.cast_one]
    ring

private theorem exists_last_three_perm_lt_two {n : ℕ} (S : Vec2) (u : Fin n → Vec2)
    (a b c : Fin n) (ha : ‖u a‖ = 1) (hb : ‖u b‖ = 1) (hc : ‖u c‖ = 1)
    (hS : ‖S‖ < 2) (hzero : S + (u a + u b + u c) = 0) :
    ∃ x y z : Fin n,
      ((x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
       (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
       (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a)) ∧
      ‖S + u x‖ < 2 := by
  have hS_eq : S = -(u a + u b + u c) := eq_neg_of_add_eq_zero_left hzero
  have hSa : S + u a = -(u b + u c) := by rw [hS_eq]; abel
  have hSb : S + u b = -(u c + u a) := by rw [hS_eq]; abel
  have hSc : S + u c = -(u a + u b) := by rw [hS_eq]; abel
  have hsum_sq : ‖u b + u c‖ ^ 2 + ‖u c + u a‖ ^ 2 + ‖u a + u b‖ ^ 2 =
      ‖u a + u b + u c‖ ^ 2 + ‖u a‖ ^ 2 + ‖u b‖ ^ 2 + ‖u c‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real,
      norm_add_sq_real, norm_add_sq_real,
      inner_add_left, real_inner_comm (u c) (u a), real_inner_comm (u c) (u b)]
    ring
  have habc_lt4 : ‖u a + u b + u c‖ ^ 2 < 4 := by
    have hnorm : ‖u a + u b + u c‖ = ‖S‖ := by rw [hS_eq, norm_neg]
    rw [hnorm]; nlinarith [norm_nonneg S]
  rw [ha, hb, hc] at hsum_sq
  have htot_lt12 : ‖S + u a‖ ^ 2 + ‖S + u b‖ ^ 2 + ‖S + u c‖ ^ 2 < 12 := by
    rw [hSa, hSb, hSc, norm_neg, norm_neg, norm_neg]; linarith
  by_cases ha4 : ‖S + u a‖ ^ 2 < 4
  · exact ⟨a, b, c, Or.inl ⟨rfl, rfl, rfl⟩, by nlinarith [norm_nonneg (S + u a)]⟩
  · by_cases hb4 : ‖S + u b‖ ^ 2 < 4
    · exact ⟨b, a, c, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
        by nlinarith [norm_nonneg (S + u b)]⟩
    · have hc4 : ‖S + u c‖ ^ 2 < 4 := by linarith
      exact ⟨c, a, b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))),
        by nlinarith [norm_nonneg (S + u c)]⟩

private theorem norm_compl_lt_two_of_weights {n : ℕ} (A : Finset (Fin n)) (u : Fin n → Vec2)
    (hu_norm : ∀ i, ‖u i‖ = 1) (hu_sum : ∑ i, u i = 0) (w : Fin n → ℝ)
    (hw : ∀ i ∈ A, 0 ≤ w i ∧ w i ≤ 1) (hw_vec : ∑ i ∈ A, w i • u i = 0)
    (hw_sum : ∑ i ∈ A, w i = (A.card : ℝ) - 2)
    (hno_eq : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a < 1 → w b < 1 → u a ≠ u b) :
    ‖∑ i ∈ Finset.univ \ A, u i‖ < 2 := by
  have hcompl : ∑ i ∈ Finset.univ \ A, u i = -∑ i ∈ A, u i := by
    have h1 := Finset.sum_sdiff (Finset.subset_univ A) (f := u)
    rw [hu_sum] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hdiff : ∑ i ∈ A, u i = ∑ i ∈ A, (1 - w i) • u i := by
    have hsub : ∑ i ∈ A, (1 - w i) • u i = ∑ i ∈ A, u i - ∑ i ∈ A, w i • u i := by
      simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
    rw [hsub, hw_vec, sub_zero]
  rw [hcompl, norm_neg, hdiff]
  refine norm_sum_smul_lt_two_of_no_eq A u hu_norm (fun i ↦ 1 - w i)
    (fun i hiA ↦ by linarith [(hw i hiA).2])
    (fun i hiA ↦ by linarith [(hw i hiA).1]) ?_
    (fun a haA b hbA hab hwa hwb ↦ hno_eq a haA b hbA hab (by linarith) (by linarith))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hw_sum]
  linarith

private theorem clean_duplicate_fractional_weights {n : ℕ} (A' : Finset (Fin n))
    (u : Fin n → Vec2) (S_target : ℝ) :
    ∀ (k_f : ℕ) (w₀ : Fin n → ℝ),
      (A'.filter (fun i ↦ 0 < w₀ i ∧ w₀ i < 1)).card = k_f →
      (∀ i ∈ A', 0 ≤ w₀ i ∧ w₀ i ≤ 1) →
      (∑ i ∈ A', w₀ i • u i = 0) →
      (∑ i ∈ A', w₀ i = S_target) →
      ∃ w'' : Fin n → ℝ,
        (∀ i ∈ A', 0 ≤ w'' i ∧ w'' i ≤ 1) ∧
        (∑ i ∈ A', w'' i • u i = 0) ∧
        (∑ i ∈ A', w'' i = S_target) ∧
        (∀ a ∈ A', ∀ b ∈ A', a ≠ b →
          0 < w'' a → w'' a < 1 → 0 < w'' b → w'' b < 1 → u a ≠ u b) := by
  classical
  intro k_f
  induction k_f using Nat.strong_induction_on with
  | ind k_f ih_f =>
    intro w₀ hkf hw₀ hw₀_vec hw₀_sum
    by_cases hclean : ∀ a ∈ A', ∀ b ∈ A', a ≠ b →
        0 < w₀ a → w₀ a < 1 → 0 < w₀ b → w₀ b < 1 → u a ≠ u b
    · exact ⟨w₀, hw₀, hw₀_vec, hw₀_sum, hclean⟩
    · push Not at hclean
      obtain ⟨p, hpA', q, hqA', hpq, hwp_pos, hwp1, hwq_pos, hwq1, hupq⟩ := hclean
      let s_pq : ℝ := w₀ p + w₀ q
      let wp' : ℝ := max 0 (s_pq - 1)
      let wq' : ℝ := min 1 s_pq
      let w₁ : Fin n → ℝ := fun i ↦ if i = p then wp' else if i = q then wq' else w₀ i
      have hsum_pq : wp' + wq' = s_pq := by
        dsimp [wp', wq', s_pq]
        rcases le_total (w₀ p + w₀ q) 1 with hle | hge
        · rw [max_eq_left (by linarith), min_eq_right hle, zero_add]
        · rw [max_eq_right (by linarith), min_eq_left hge]; ring
      have hw₁_bounds : ∀ i ∈ A', 0 ≤ w₁ i ∧ w₁ i ≤ 1 := fun i hiA' ↦ by
        dsimp [w₁]
        split_ifs with hip hiq
        · exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [(hw₀ p hpA').2, (hw₀ q hqA').2])⟩
        · exact ⟨le_min zero_le_one (by linarith [(hw₀ p hpA').1, (hw₀ q hqA').1]), min_le_left _ _⟩
        · exact hw₀ i hiA'
      have hp_val : w₁ p = wp' := by simp [w₁]
      have hq_val : w₁ q = wq' := by simp [w₁, hpq.symm]
      have hw₁_vec : ∑ i ∈ A', w₁ i • u i = 0 := by
        have hsplit₀ := Finset.add_sum_erase A' (fun i ↦ w₀ i • u i) hpA'
        have hsplit₁ := Finset.add_sum_erase A' (fun i ↦ w₁ i • u i) hpA'
        have hq_er : q ∈ A'.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hqA'⟩
        have hsplit₀' := Finset.add_sum_erase (A'.erase p) (fun i ↦ w₀ i • u i) hq_er
        have hsplit₁' := Finset.add_sum_erase (A'.erase p) (fun i ↦ w₁ i • u i) hq_er
        have hrest : ∑ i ∈ (A'.erase p).erase q, w₁ i • u i =
            ∑ i ∈ (A'.erase p).erase q, w₀ i • u i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hiq : i ≠ q := Finset.ne_of_mem_erase hi
            have hip : i ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
            simp [w₁, hip, hiq]
        rw [← hsplit₁, ← hsplit₁', hp_val, hq_val, hrest]
        have hcomb : wp' • u p + wq' • u q = w₀ p • u p + w₀ q • u q := by
          rw [← hupq, ← add_smul, ← add_smul, hsum_pq]
        calc wp' • u p + (wq' • u q + ∑ i ∈ (A'.erase p).erase q, w₀ i • u i)
            = (wp' • u p + wq' • u q) + ∑ i ∈ (A'.erase p).erase q, w₀ i • u i := by abel
          _ = (w₀ p • u p + w₀ q • u q) + ∑ i ∈ (A'.erase p).erase q, w₀ i • u i := by
              rw [hcomb]
          _ = w₀ p • u p + (w₀ q • u q + ∑ i ∈ (A'.erase p).erase q, w₀ i • u i) := by abel
          _ = 0 := by rw [hsplit₀', hsplit₀, hw₀_vec]
      have hw₁_sum : ∑ i ∈ A', w₁ i = S_target := by
        have hsplit₀ := Finset.add_sum_erase A' w₀ hpA'
        have hsplit₁ := Finset.add_sum_erase A' w₁ hpA'
        have hq_er : q ∈ A'.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hqA'⟩
        have hsplit₀' := Finset.add_sum_erase (A'.erase p) w₀ hq_er
        have hsplit₁' := Finset.add_sum_erase (A'.erase p) w₁ hq_er
        have hrest : ∑ i ∈ (A'.erase p).erase q, w₁ i =
            ∑ i ∈ (A'.erase p).erase q, w₀ i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hiq : i ≠ q := Finset.ne_of_mem_erase hi
            have hip : i ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
            simp [w₁, hip, hiq]
        linarith [hsplit₀, hsplit₁, hsplit₀', hsplit₁', hrest, hp_val, hq_val, hsum_pq, hw₀_sum]
      have hm_lt : (A'.filter (fun i ↦ 0 < w₁ i ∧ w₁ i < 1)).card < k_f := by
        rcases le_total (w₀ p + w₀ q) 1 with hle | hge
        · have hp_in_F : p ∈ A'.filter (fun i ↦ 0 < w₀ i ∧ w₀ i < 1) :=
            Finset.mem_filter.mpr ⟨hpA', hwp_pos, hwp1⟩
          have hsub_F : A'.filter (fun i ↦ 0 < w₁ i ∧ w₁ i < 1) ⊆
              (A'.filter (fun i ↦ 0 < w₀ i ∧ w₀ i < 1)).erase p := by
            intro i hi
            have hiA' : i ∈ A' := (Finset.mem_filter.mp hi).1
            have hi_lt : 0 < w₁ i ∧ w₁ i < 1 := (Finset.mem_filter.mp hi).2
            have hip : i ≠ p := by
              intro h; rw [h, hp_val] at hi_lt; dsimp [wp', s_pq] at hi_lt
              rw [max_eq_left (by linarith)] at hi_lt; linarith [hi_lt.1]
            refine Finset.mem_erase.mpr ⟨hip, Finset.mem_filter.mpr ⟨hiA', ?_⟩⟩
            by_cases hiq : i = q
            · rw [hiq] at hi_lt ⊢; rw [hq_val] at hi_lt; dsimp [wq', s_pq] at hi_lt
              exact ⟨hwq_pos, hwq1⟩
            · have hwi : w₁ i = w₀ i := by simp [w₁, hip, hiq]
              rwa [← hwi]
          have hlt := Finset.card_erase_lt_of_mem hp_in_F
          have hle_c := Finset.card_le_card hsub_F
          omega
        · have hq_in_F : q ∈ A'.filter (fun i ↦ 0 < w₀ i ∧ w₀ i < 1) :=
            Finset.mem_filter.mpr ⟨hqA', hwq_pos, hwq1⟩
          have hsub_F : A'.filter (fun i ↦ 0 < w₁ i ∧ w₁ i < 1) ⊆
              (A'.filter (fun i ↦ 0 < w₀ i ∧ w₀ i < 1)).erase q := by
            intro i hi
            have hiA' : i ∈ A' := (Finset.mem_filter.mp hi).1
            have hi_lt : 0 < w₁ i ∧ w₁ i < 1 := (Finset.mem_filter.mp hi).2
            have hiq : i ≠ q := by
              intro h; rw [h, hq_val] at hi_lt; dsimp [wq', s_pq] at hi_lt
              rw [min_eq_left hge] at hi_lt; linarith [hi_lt.2]
            refine Finset.mem_erase.mpr ⟨hiq, Finset.mem_filter.mpr ⟨hiA', ?_⟩⟩
            by_cases hip : i = p
            · rw [hip] at hi_lt ⊢; rw [hp_val] at hi_lt; dsimp [wp', s_pq] at hi_lt
              exact ⟨hwp_pos, hwp1⟩
            · have hwi : w₁ i = w₀ i := by simp [w₁, hip, hiq]
              rwa [← hwi]
          have hlt := Finset.card_erase_lt_of_mem hq_in_F
          have hle_c := Finset.card_le_card hsub_F
          omega
      exact ih_f _ hm_lt w₁ rfl hw₁_bounds hw₁_vec hw₁_sum

private theorem weights_zero_of_duplicate_dir {n : ℕ} (A' : Finset (Fin n))
    (u : Fin n → Vec2) (hu_norm : ∀ i, ‖u i‖ = 1) (hu_sum : ∑ i, u i = 0)
    (w₀ : Fin n → ℝ) (hw₀ : ∀ i ∈ A', 0 ≤ w₀ i ∧ w₀ i ≤ 1)
    (hw₀_vec : ∑ i ∈ A', w₀ i • u i = 0) (hw₀_sum : ∑ i ∈ A', w₀ i = (A'.card : ℝ) - 2)
    (hclean_pos : ∀ a ∈ A', ∀ b ∈ A', a ≠ b →
      0 < w₀ a → w₀ a < 1 → 0 < w₀ b → w₀ b < 1 → u a ≠ u b)
    (hlt2 : ¬‖∑ i ∈ Finset.univ \ A', u i‖ < 2)
    (a : Fin n) (haA' : a ∈ A') (b : Fin n) (hbA' : b ∈ A') (hab : a ≠ b)
    (hwa1 : w₀ a < 1) (hwb1 : w₀ b < 1) (huab : u a = u b) :
    w₀ a = 0 ∧ w₀ b = 0 := by
  classical
  by_cases ha0 : w₀ a = 0
  · by_cases hb0 : w₀ b = 0
    · exact ⟨ha0, hb0⟩
    · exfalso
      have hwb_pos : 0 < w₀ b := lt_of_le_of_ne (hw₀ b hbA').1 (Ne.symm hb0)
      let B' : Finset (Fin n) := (A'.erase a).erase b
      have hbA'' : b ∈ A'.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbA'⟩
      have hsum_1w : ∑ i ∈ A', (1 - w₀ i) = 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          hw₀_sum]
        linarith
      have hsplit_s : ∑ i ∈ A', (1 - w₀ i) = (2 - w₀ b) + ∑ i ∈ B', (1 - w₀ i) := by
        have h1 := Finset.add_sum_erase A' (fun i ↦ 1 - w₀ i) haA'
        have h2 := Finset.add_sum_erase (A'.erase a) (fun i ↦ 1 - w₀ i) hbA''
        dsimp [B']; rw [← h1, ← h2, ha0]; ring
      have hB'_pos_sum : 0 < ∑ i ∈ B', (1 - w₀ i) := by linarith
      obtain ⟨d, hdB', hd_pos⟩ : ∃ d ∈ B', 0 < 1 - w₀ d := by
        by_contra hno; push Not at hno
        have hle0 := Finset.sum_nonpos hno
        linarith
      have hdA' : d ∈ A' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hdB')
      have hdb : d ≠ b := Finset.ne_of_mem_erase hdB'
      have hwd1 : w₀ d < 1 := by linarith
      have hud_ne : u d ≠ u a := by
        rcases eq_or_lt_of_le (hw₀ d hdA').1 with hd0 | hwd_pos
        · intro hud_eq
          have h1 := Finset.add_sum_erase A' (fun i ↦ 1 - w₀ i) haA'
          have h2 := Finset.add_sum_erase (A'.erase a) (fun i ↦ 1 - w₀ i) hbA''
          have h3 := Finset.add_sum_erase B' (fun i ↦ 1 - w₀ i) hdB'
          have hrem_nonneg : 0 ≤ ∑ i ∈ B'.erase d, (1 - w₀ i) :=
            Finset.sum_nonneg fun i hi ↦ by
              have hiA' : i ∈ A' := Finset.mem_of_mem_erase
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
              linarith [(hw₀ i hiA').2]
          dsimp [B'] at h3
          linarith [hsum_1w, h1, h2, h3, ha0, hd0, hwb_pos, hrem_nonneg]
        · exact fun hud_eq ↦ hclean_pos d hdA' b hbA' hdb hwd_pos hwd1 hwb_pos hwb1
            (hud_eq.trans huab)
      have hdiff : ∑ i ∈ A', u i = ∑ i ∈ A', (1 - w₀ i) • u i := by
        have hsub : ∑ i ∈ A', (1 - w₀ i) • u i = ∑ i ∈ A', u i - ∑ i ∈ A', w₀ i • u i := by
          simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
        rw [hsub, hw₀_vec, sub_zero]
      have hcompl_eq : ∑ i ∈ Finset.univ \ A', u i = -∑ i ∈ A', u i := by
        have h1 := Finset.sum_sdiff (Finset.subset_univ A') (f := u)
        rw [hu_sum] at h1; exact eq_neg_of_add_eq_zero_left h1
      have hlt_ad : ‖(2 - w₀ b) • u a + (1 - w₀ d) • u d‖ < (2 - w₀ b) + (1 - w₀ d) := by
        have hsq_lt : ‖(2 - w₀ b) • u a + (1 - w₀ d) • u d‖ ^ 2 <
            ((2 - w₀ b) + (1 - w₀ d)) ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
            hu_norm a, hu_norm d, mul_one, mul_one, inner_smul_left, inner_smul_right,
            starRingEnd_apply, star_trivial]
          have hinner_lt : ⟪u a, u d⟫_ℝ < 1 := by
            have hne_sub : u a - u d ≠ 0 := sub_ne_zero.mpr hud_ne.symm
            have hpos : 0 < ‖u a - u d‖ ^ 2 :=
              sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne_sub)
            rw [norm_sub_sq_real, hu_norm a, hu_norm d] at hpos
            norm_num at hpos; linarith
          nlinarith [mul_pos (show 0 < 2 - w₀ b by linarith) hd_pos]
        nlinarith [norm_nonneg ((2 - w₀ b) • u a + (1 - w₀ d) • u d)]
      have h1 := Finset.add_sum_erase A' (fun i ↦ (1 - w₀ i) • u i) haA'
      have h2 := Finset.add_sum_erase (A'.erase a) (fun i ↦ (1 - w₀ i) • u i) hbA''
      have h3 := Finset.add_sum_erase B' (fun i ↦ (1 - w₀ i) • u i) hdB'
      have h3s := Finset.add_sum_erase B' (fun i ↦ 1 - w₀ i) hdB'
      have hrem_tri : ‖∑ i ∈ B'.erase d, (1 - w₀ i) • u i‖ ≤
          ∑ i ∈ B'.erase d, (1 - w₀ i) := by
        calc ‖∑ i ∈ B'.erase d, (1 - w₀ i) • u i‖
            ≤ ∑ i ∈ B'.erase d, ‖(1 - w₀ i) • u i‖ := norm_sum_le _ _
          _ = ∑ i ∈ B'.erase d, (1 - w₀ i) := Finset.sum_congr rfl fun i hi ↦ by
              have hiA' : i ∈ A' := Finset.mem_of_mem_erase
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hw₀ i hiA').2]),
                hu_norm i, mul_one]
      have htot_lt2 : ‖∑ i ∈ A', (1 - w₀ i) • u i‖ < 2 := by
        have heq_u : ∑ i ∈ A', (1 - w₀ i) • u i =
            ((2 - w₀ b) • u a + (1 - w₀ d) • u d) +
              ∑ i ∈ B'.erase d, (1 - w₀ i) • u i := by
          dsimp [B'] at h3
          rw [← h1, ← h2, ← h3, ha0, huab]
          module
        rw [heq_u]
        calc ‖((2 - w₀ b) • u a + (1 - w₀ d) • u d) +
                ∑ i ∈ B'.erase d, (1 - w₀ i) • u i‖
            ≤ ‖(2 - w₀ b) • u a + (1 - w₀ d) • u d‖ +
                ‖∑ i ∈ B'.erase d, (1 - w₀ i) • u i‖ := norm_add_le _ _
          _ < ((2 - w₀ b) + (1 - w₀ d)) + ∑ i ∈ B'.erase d, (1 - w₀ i) := by linarith
          _ = 2 := by linarith [hsum_1w, hsplit_s, h3s]
      apply hlt2
      rw [hcompl_eq, norm_neg, hdiff]
      exact htot_lt2
  · exfalso
    have hwa_pos : 0 < w₀ a := lt_of_le_of_ne (hw₀ a haA').1 (Ne.symm ha0)
    by_cases hb0 : w₀ b = 0
    · let B' : Finset (Fin n) := (A'.erase b).erase a
      have haA'' : a ∈ A'.erase b := Finset.mem_erase.mpr ⟨hab, haA'⟩
      have hsum_1w : ∑ i ∈ A', (1 - w₀ i) = 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          hw₀_sum]
        linarith
      have hsplit_s : ∑ i ∈ A', (1 - w₀ i) = (2 - w₀ a) + ∑ i ∈ B', (1 - w₀ i) := by
        have h1 := Finset.add_sum_erase A' (fun i ↦ 1 - w₀ i) hbA'
        have h2 := Finset.add_sum_erase (A'.erase b) (fun i ↦ 1 - w₀ i) haA''
        dsimp [B']; rw [← h1, ← h2, hb0]; ring
      have hB'_pos_sum : 0 < ∑ i ∈ B', (1 - w₀ i) := by linarith
      obtain ⟨d, hdB', hd_pos⟩ : ∃ d ∈ B', 0 < 1 - w₀ d := by
        by_contra hno; push Not at hno
        have hle0 := Finset.sum_nonpos hno
        linarith
      have hdA' : d ∈ A' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hdB')
      have hda : d ≠ a := Finset.ne_of_mem_erase hdB'
      have hwd1 : w₀ d < 1 := by linarith
      have hud_ne : u d ≠ u b := by
        rcases eq_or_lt_of_le (hw₀ d hdA').1 with hd0 | hwd_pos
        · intro hud_eq
          have h1 := Finset.add_sum_erase A' (fun i ↦ 1 - w₀ i) hbA'
          have h2 := Finset.add_sum_erase (A'.erase b) (fun i ↦ 1 - w₀ i) haA''
          have h3 := Finset.add_sum_erase B' (fun i ↦ 1 - w₀ i) hdB'
          have hrem_nonneg : 0 ≤ ∑ i ∈ B'.erase d, (1 - w₀ i) :=
            Finset.sum_nonneg fun i hi ↦ by
              have hiA' : i ∈ A' := Finset.mem_of_mem_erase
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
              linarith [(hw₀ i hiA').2]
          dsimp [B'] at h3
          linarith [hsum_1w, h1, h2, h3, hb0, hd0, hwa_pos, hrem_nonneg]
        · exact fun hud_eq ↦ hclean_pos d hdA' a haA' hda hwd_pos hwd1 hwa_pos hwa1
            (hud_eq.trans huab.symm)
      have hdiff : ∑ i ∈ A', u i = ∑ i ∈ A', (1 - w₀ i) • u i := by
        have hsub : ∑ i ∈ A', (1 - w₀ i) • u i = ∑ i ∈ A', u i - ∑ i ∈ A', w₀ i • u i := by
          simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
        rw [hsub, hw₀_vec, sub_zero]
      have hcompl_eq : ∑ i ∈ Finset.univ \ A', u i = -∑ i ∈ A', u i := by
        have h1 := Finset.sum_sdiff (Finset.subset_univ A') (f := u)
        rw [hu_sum] at h1; exact eq_neg_of_add_eq_zero_left h1
      have hlt_bd : ‖(2 - w₀ a) • u b + (1 - w₀ d) • u d‖ < (2 - w₀ a) + (1 - w₀ d) := by
        have hsq_lt : ‖(2 - w₀ a) • u b + (1 - w₀ d) • u d‖ ^ 2 <
            ((2 - w₀ a) + (1 - w₀ d)) ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
            hu_norm b, hu_norm d, mul_one, mul_one, inner_smul_left, inner_smul_right,
            starRingEnd_apply, star_trivial]
          have hinner_lt : ⟪u b, u d⟫_ℝ < 1 := by
            have hne_sub : u b - u d ≠ 0 := sub_ne_zero.mpr hud_ne.symm
            have hpos : 0 < ‖u b - u d‖ ^ 2 :=
              sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne_sub)
            rw [norm_sub_sq_real, hu_norm b, hu_norm d] at hpos
            norm_num at hpos; linarith
          nlinarith [mul_pos (show 0 < 2 - w₀ a by linarith) hd_pos]
        nlinarith [norm_nonneg ((2 - w₀ a) • u b + (1 - w₀ d) • u d)]
      have h1 := Finset.add_sum_erase A' (fun i ↦ (1 - w₀ i) • u i) hbA'
      have h2 := Finset.add_sum_erase (A'.erase b) (fun i ↦ (1 - w₀ i) • u i) haA''
      have h3 := Finset.add_sum_erase B' (fun i ↦ (1 - w₀ i) • u i) hdB'
      have h3s := Finset.add_sum_erase B' (fun i ↦ 1 - w₀ i) hdB'
      have hrem_tri : ‖∑ i ∈ B'.erase d, (1 - w₀ i) • u i‖ ≤
          ∑ i ∈ B'.erase d, (1 - w₀ i) := by
        calc ‖∑ i ∈ B'.erase d, (1 - w₀ i) • u i‖
            ≤ ∑ i ∈ B'.erase d, ‖(1 - w₀ i) • u i‖ := norm_sum_le _ _
          _ = ∑ i ∈ B'.erase d, (1 - w₀ i) := Finset.sum_congr rfl fun i hi ↦ by
              have hiA' : i ∈ A' := Finset.mem_of_mem_erase
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hw₀ i hiA').2]),
                hu_norm i, mul_one]
      have htot_lt2 : ‖∑ i ∈ A', (1 - w₀ i) • u i‖ < 2 := by
        have heq_u : ∑ i ∈ A', (1 - w₀ i) • u i =
            ((2 - w₀ a) • u b + (1 - w₀ d) • u d) +
              ∑ i ∈ B'.erase d, (1 - w₀ i) • u i := by
          dsimp [B'] at h3
          rw [← h1, ← h2, ← h3, hb0, huab]
          module
        rw [heq_u]
        calc ‖((2 - w₀ a) • u b + (1 - w₀ d) • u d) +
                ∑ i ∈ B'.erase d, (1 - w₀ i) • u i‖
            ≤ ‖(2 - w₀ a) • u b + (1 - w₀ d) • u d‖ +
                ‖∑ i ∈ B'.erase d, (1 - w₀ i) • u i‖ := norm_add_le _ _
          _ < ((2 - w₀ a) + (1 - w₀ d)) + ∑ i ∈ B'.erase d, (1 - w₀ i) := by linarith
          _ = 2 := by linarith [hsum_1w, hsplit_s, h3s]
      apply hlt2
      rw [hcompl_eq, norm_neg, hdiff]
      exact htot_lt2
    · exact hclean_pos a haA' b hbA' hab hwa_pos hwa1
        (lt_of_le_of_ne (hw₀ b hbA').1 (Ne.symm hb0)) hwb1 huab

private theorem steinitz_prefix_step {n : ℕ} (u : Fin n → Vec2)
    (hu_norm : ∀ i : Fin n, ‖u i‖ = 1) (hu_sum : ∑ i : Fin n, u i = 0)
    (m : ℕ) (hm : m + 1 ≤ n - 3)
    (L : List (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℝ)
    (hnodup : L.Nodup) (hlen : L.length = m) (hcard : A.card = n - m)
    (hcompl_mem : ∀ i, i ∈ L ↔ i ∉ A)
    (hpref : ∀ r ≤ m, ‖((L.take r).map u).sum‖ < 2)
    (hw : ∀ i ∈ A, 0 ≤ w i ∧ w i ≤ 1)
    (hw_vec : ∑ i ∈ A, w i • u i = 0)
    (hw_sum : ∑ i ∈ A, w i = ((n - m : ℕ) : ℝ) - 2) :
    ∃ (L₁ : List (Fin n)) (A₁ : Finset (Fin n)) (w₁ : Fin n → ℝ),
      L₁.Nodup ∧ L₁.length = m + 1 ∧ A₁.card = n - (m + 1) ∧
      (∀ i, i ∈ L₁ ↔ i ∉ A₁) ∧
      (∀ r ≤ m + 1, ‖((L₁.take r).map u).sum‖ < 2) ∧
      (∀ i ∈ A₁, 0 ≤ w₁ i ∧ w₁ i ≤ 1) ∧
      (∑ i ∈ A₁, w₁ i • u i = 0) ∧
      (∑ i ∈ A₁, w₁ i = ((n - (m + 1) : ℕ) : ℝ) - 2) := by
  classical
  have hA4 : 4 ≤ A.card := by omega
  obtain ⟨c, w', hcA, hw', hw'_vec, hw'_sum⟩ :=
    step_drop_one_vertex A hA4 u w hw hw_vec (hcard ▸ hw_sum)
  let A' : Finset (Fin n) := A.erase c
  have hcard' : A'.card = n - (m + 1) := by rw [Finset.card_erase_of_mem hcA, hcard]; omega
  have hL_sum : (L.map u).sum = ∑ i ∈ Finset.univ \ A, u i := by
    have htoF : L.toFinset = Finset.univ \ A := by
      ext i; simp [List.mem_toFinset, hcompl_mem]
    rw [← List.sum_toFinset _ hnodup, htoF]
  have hS_lt2 : ‖(L.map u).sum‖ < 2 := by
    have htake : L.take m = L := by rw [← hlen, List.take_length]
    have hp := hpref m le_rfl
    rwa [htake] at hp
  have hstep_res :
      (∃ w'' : Fin n → ℝ,
        (∀ i ∈ A', 0 ≤ w'' i ∧ w'' i ≤ 1) ∧
        (∑ i ∈ A', w'' i • u i = 0) ∧
        (∑ i ∈ A', w'' i = ((n - (m + 1) : ℕ) : ℝ) - 2) ∧
        ‖∑ i ∈ Finset.univ \ A', u i‖ < 2) ∨
      (∃ (a : Fin n) (w_sw : Fin n → ℝ), a ∈ A ∧
        ‖(L.map u).sum + u a‖ < 2 ∧
        (∀ i ∈ A.erase a, 0 ≤ w_sw i ∧ w_sw i ≤ 1) ∧
        (∑ i ∈ A.erase a, w_sw i • u i = 0) ∧
        (∑ i ∈ A.erase a, w_sw i = ((n - (m + 1) : ℕ) : ℝ) - 2)) := by
    obtain ⟨w₀, hw₀, hw₀_vec, hw₀_sum, hclean_pos⟩ :=
      clean_duplicate_fractional_weights A' u (((n - (m + 1) : ℕ) : ℝ) - 2)
        _ w' rfl hw' hw'_vec (hcard' ▸ hw'_sum)
    by_cases hlt2 : ‖∑ i ∈ Finset.univ \ A', u i‖ < 2
    · exact Or.inl ⟨w₀, hw₀, hw₀_vec, hw₀_sum, hlt2⟩
    · have hnot_all_ne : ¬(∀ a ∈ A', ∀ b ∈ A', a ≠ b → w₀ a < 1 → w₀ b < 1 → u a ≠ u b) := by
        intro hall
        exact hlt2 (norm_compl_lt_two_of_weights A' u hu_norm hu_sum w₀ hw₀ hw₀_vec
          (hcard' ▸ hw₀_sum) hall)
      push Not at hnot_all_ne
      obtain ⟨a, haA', b, hbA', hab, hwa1, hwb1, huab⟩ := hnot_all_ne
      have hboth0 : w₀ a = 0 ∧ w₀ b = 0 :=
        weights_zero_of_duplicate_dir A' u hu_norm hu_sum w₀ hw₀ hw₀_vec
          (hcard' ▸ hw₀_sum) hclean_pos hlt2 a haA' b hbA' hab hwa1 hwb1 huab
      rcases hboth0 with ⟨hwa0, hwb0⟩
      have haA : a ∈ A := Finset.mem_of_mem_erase haA'
      have hac : a ≠ c := Finset.ne_of_mem_erase haA'
      have hbA : b ∈ A := Finset.mem_of_mem_erase hbA'
      have hdiff : ∑ i ∈ A', u i = ∑ i ∈ A', (1 - w₀ i) • u i := by
        have hsub : ∑ i ∈ A', (1 - w₀ i) • u i = ∑ i ∈ A', u i - ∑ i ∈ A', w₀ i • u i := by
          simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
        rw [hsub, hw₀_vec, sub_zero]
      have hsum_1w : ∑ i ∈ A', (1 - w₀ i) = 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          hw₀_sum, hcard']
        linarith
      let B' : Finset (Fin n) := (A'.erase a).erase b
      have hbA'' : b ∈ A'.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbA'⟩
      have hsplit_u : ∑ i ∈ A', (1 - w₀ i) • u i =
          (u a + u b) + ∑ i ∈ B', (1 - w₀ i) • u i := by
        have h1 := Finset.add_sum_erase A' (fun i ↦ (1 - w₀ i) • u i) haA'
        have h2 := Finset.add_sum_erase (A'.erase a) (fun i ↦ (1 - w₀ i) • u i) hbA''
        dsimp [B']; rw [← h1, ← h2, hwa0, hwb0]; simp [add_assoc]
      have hsplit_s : ∑ i ∈ A', (1 - w₀ i) = 2 + ∑ i ∈ B', (1 - w₀ i) := by
        have h1 := Finset.add_sum_erase A' (fun i ↦ 1 - w₀ i) haA'
        have h2 := Finset.add_sum_erase (A'.erase a) (fun i ↦ 1 - w₀ i) hbA''
        dsimp [B']; rw [← h1, ← h2, hwa0, hwb0]; norm_num; ring
      have hB'_zero : ∀ i ∈ B', 1 - w₀ i = 0 := fun i hiB ↦ by
        have hnonneg : ∀ j ∈ B', 0 ≤ 1 - w₀ j := fun j hj ↦ by
          have hjA' : j ∈ A' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)
          linarith [(hw₀ j hjA').2]
        have hsum0 : ∑ j ∈ B', (1 - w₀ j) = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i hiB
      have hB'_one : ∀ i ∈ B', w₀ i = 1 := fun i hiB ↦ by linarith [hB'_zero i hiB]
      have hB'_vec0 : ∑ i ∈ B', u i = 0 := by
        have h1 : ∑ i ∈ B', w₀ i • u i = 0 := by
          have hB'_sub_A' : B' ⊆ A' :=
            (Finset.erase_subset b (A'.erase a)).trans (Finset.erase_subset a A')
          have hsub := Finset.sum_subset (f := fun i ↦ w₀ i • u i) hB'_sub_A'
            (fun i hiA' hiB ↦ by
              have : i = a ∨ i = b := by
                by_contra hne; push Not at hne
                exact hiB (Finset.mem_erase.mpr ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, hiA'⟩⟩)
              rcases this with rfl | rfl
              · rw [hwa0, zero_smul]
              · rw [hwb0, zero_smul])
          exact hsub.trans hw₀_vec
        have h2 : ∑ i ∈ B', w₀ i • u i = ∑ i ∈ B', u i :=
          Finset.sum_congr rfl fun i hiB ↦ by rw [hB'_one i hiB, one_smul]
        rw [← h2, h1]
      have hcompl_eq : ∑ i ∈ Finset.univ \ A', u i = -∑ i ∈ A', u i := by
        have h1 := Finset.sum_sdiff (Finset.subset_univ A') (f := u)
        rw [hu_sum] at h1; exact eq_neg_of_add_eq_zero_left h1
      have hB'_vec : ∑ i ∈ B', (1 - w₀ i) • u i = 0 :=
        Finset.sum_eq_zero fun i hiB ↦ by rw [hB'_zero i hiB, zero_smul]
      have hcompl_val : ∑ i ∈ Finset.univ \ A', u i = -(2 : ℝ) • u a := by
        rw [hcompl_eq, hdiff, hsplit_u, hB'_vec, add_zero, huab]
        module
      have hsdiff_c : ∑ i ∈ Finset.univ \ A', u i = (L.map u).sum + u c := by
        have hsub_A : Finset.univ \ A' = insert c (Finset.univ \ A) := by
          ext i; simp [A']; tauto
        have hc_not_sdiff : c ∉ Finset.univ \ A := by simp [hcA]
        rw [hsub_A, Finset.sum_insert hc_not_sdiff, hL_sum, add_comm]
      have hLc_eq : (L.map u).sum + u c = -(2 : ℝ) • u a := hsdiff_c.symm.trans hcompl_val
      have hLa_eq : (L.map u).sum + u a = -(u a + u c) := by
        have h1 : ((L.map u).sum + u c) + u a = -(2 : ℝ) • u a + u a :=
          congrArg (· + u a) hLc_eq
        have h2 : -(2 : ℝ) • u a + u a = -u a := by module
        rw [h2] at h1
        calc (L.map u).sum + u a = ((L.map u).sum + u c) + u a - u c := by abel
          _ = -u a - u c := by rw [h1]
          _ = -(u a + u c) := by abel
      have huc_ne_a : u c ≠ u a := by
        intro heq
        rw [heq] at hLc_eq
        have hL3 : (L.map u).sum = -(3 : ℝ) • u a := by
          calc (L.map u).sum = ((L.map u).sum + u a) - u a := by abel
            _ = -(2 : ℝ) • u a - u a := by rw [hLc_eq]
            _ = -(3 : ℝ) • u a := by module
        rw [hL3, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 3), hu_norm a] at hS_lt2
        linarith
      have hLa_lt2 : ‖(L.map u).sum + u a‖ < 2 := by
        rw [hLa_eq, norm_neg]
        have hsq_lt : ‖u a + u c‖ ^ 2 < 4 := by
          rw [norm_add_sq_real, hu_norm a, hu_norm c]
          have hinner_lt : ⟪u a, u c⟫_ℝ < 1 := by
            have hne_sub : u a - u c ≠ 0 := sub_ne_zero.mpr huc_ne_a.symm
            have hpos : 0 < ‖u a - u c‖ ^ 2 :=
              sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne_sub)
            rw [norm_sub_sq_real, hu_norm a, hu_norm c] at hpos
            norm_num at hpos
            linarith
          linarith
        nlinarith [norm_nonneg (u a + u c)]
      let w_sw : Fin n → ℝ := fun i ↦ if i ∈ B' then 1 else 0
      have hAer_eq : A.erase a = insert c (insert b B') := by
        ext i
        by_cases hic : i = c
        · rw [hic]; simp [hcA, hac.symm]
        · simp only [A', B', Finset.mem_erase, Finset.mem_insert]
          by_cases hib : i = b <;> by_cases hia : i = a <;>
            simp [hic, hib, hia, hbA, hab, hab.symm, hac]
      have hc_not_B : c ∉ B' := fun h ↦
        Finset.notMem_erase c A (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hb_not_B : b ∉ B' := Finset.notMem_erase b (A'.erase a)
      have hc_not_bB : c ∉ insert b B' := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨(Finset.ne_of_mem_erase hbA').symm, hc_not_B⟩
      refine Or.inr ⟨a, w_sw, haA, hLa_lt2, fun i hi ↦ ?_, ?_, ?_⟩
      · dsimp [w_sw]; split_ifs <;> norm_num
      · rw [hAer_eq, Finset.sum_insert hc_not_bB, Finset.sum_insert hb_not_B]
        have hwc0 : w_sw c = 0 := ite_eq_right_iff.mpr fun h ↦ (hc_not_B h).elim
        have hwb0' : w_sw b = 0 := ite_eq_right_iff.mpr fun h ↦ (hb_not_B h).elim
        have hB'_sw : ∑ i ∈ B', w_sw i • u i = ∑ i ∈ B', u i :=
          Finset.sum_congr rfl fun i hi ↦ by simp [w_sw, hi]
        rw [hwc0, hwb0', zero_smul, zero_smul, zero_add, zero_add, hB'_sw, hB'_vec0]
      · rw [hAer_eq, Finset.sum_insert hc_not_bB, Finset.sum_insert hb_not_B]
        have hwc0 : w_sw c = 0 := ite_eq_right_iff.mpr fun h ↦ (hc_not_B h).elim
        have hwb0' : w_sw b = 0 := ite_eq_right_iff.mpr fun h ↦ (hb_not_B h).elim
        have hB'_sw : ∑ i ∈ B', w_sw i = (B'.card : ℝ) := by
          have : ∑ i ∈ B', w_sw i = ∑ _i ∈ B', (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ (h hi).elim
          rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hB'_card : B'.card + 2 = (A.erase a).card := by
          rw [hAer_eq, Finset.card_insert_of_notMem hc_not_bB,
            Finset.card_insert_of_notMem hb_not_B]
        have hAer_card : (A.erase a).card = n - (m + 1) := by
          rw [Finset.card_erase_of_mem haA, hcard]; omega
        rw [hwc0, hwb0', zero_add, zero_add, hB'_sw]
        have hcast : ((B'.card + 2 : ℕ) : ℝ) = ((n - (m + 1) : ℕ) : ℝ) := by
          exact_mod_cast (hB'_card.trans hAer_card)
        rw [Nat.cast_add, Nat.cast_ofNat] at hcast
        linarith
  -- Conclude the `m + 1` step from either branch of `hstep_res`!
  have hfinish : ∀ (v : Fin n) (w_next : Fin n → ℝ), v ∈ A →
      ‖(L.map u).sum + u v‖ < 2 →
      (∀ i ∈ A.erase v, 0 ≤ w_next i ∧ w_next i ≤ 1) →
      (∑ i ∈ A.erase v, w_next i • u i = 0) →
      (∑ i ∈ A.erase v, w_next i = ((n - (m + 1) : ℕ) : ℝ) - 2) →
      ∃ (L₁ : List (Fin n)) (A₁ : Finset (Fin n)) (w₁ : Fin n → ℝ),
        L₁.Nodup ∧ L₁.length = m + 1 ∧ A₁.card = n - (m + 1) ∧
        (∀ i, i ∈ L₁ ↔ i ∉ A₁) ∧
        (∀ r ≤ m + 1, ‖((L₁.take r).map u).sum‖ < 2) ∧
        (∀ i ∈ A₁, 0 ≤ w₁ i ∧ w₁ i ≤ 1) ∧
        (∑ i ∈ A₁, w₁ i • u i = 0) ∧
        (∑ i ∈ A₁, w₁ i = ((n - (m + 1) : ℕ) : ℝ) - 2) := by
    intro v w_next hvA hLv_lt2 hw_n hw_n_vec hw_n_sum
    have hv_not_L : v ∉ L := fun h ↦ (hcompl_mem v).mp h hvA
    refine ⟨L ++ [v], A.erase v, w_next, ?_, by simp [hlen],
      by rw [Finset.card_erase_of_mem hvA, hcard]; omega, ?_, ?_, hw_n, hw_n_vec, hw_n_sum⟩
    · rw [List.nodup_append]
      refine ⟨hnodup, List.nodup_singleton v, ?_⟩
      intro x hx y hy hEq; simp only [List.mem_singleton] at hy; subst hy; subst hEq
      exact hv_not_L hx
    · intro i
      simp only [List.mem_append, List.mem_singleton, Finset.mem_erase, not_and_or, not_not]
      rw [hcompl_mem i]; tauto
    · intro r hr
      by_cases hrm : r ≤ m
      · have htake : (L ++ [v]).take r = L.take r :=
          List.take_append_of_le_length (by omega)
        rw [htake]; exact hpref r hrm
      · have hreq : r = m + 1 := by omega
        subst hreq
        have hlen1 : (L ++ [v]).length = m + 1 := by simp [hlen]
        rw [← hlen1, List.take_length, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
        exact hLv_lt2
  rcases hstep_res with ⟨w'', hw'', hw''_vec, hw''_sum, hlt2⟩ |
    ⟨a, w_sw, haA, hLa_lt2, hw_sw, hw_sw_vec, hw_sw_sum⟩
  · have hLc_lt2 : ‖(L.map u).sum + u c‖ < 2 := by
      have hsdiff_c : ∑ i ∈ Finset.univ \ A', u i = (L.map u).sum + u c := by
        have hsub_A : Finset.univ \ A' = insert c (Finset.univ \ A) := by
          ext i; simp [A']; tauto
        have hc_not_sdiff : c ∉ Finset.univ \ A := by simp [hcA]
        rw [hsub_A, Finset.sum_insert hc_not_sdiff, hL_sum, add_comm]
      rw [← hsdiff_c]; exact hlt2
    exact hfinish c w'' hcA hLc_lt2 hw'' hw''_vec hw''_sum
  · exact hfinish a w_sw haA hLa_lt2 hw_sw hw_sw_vec hw_sw_sum

private theorem exists_steinitz_prefix_chain {n : ℕ} (u : Fin n → Vec2)
    (hu_norm : ∀ i : Fin n, ‖u i‖ = 1) (hu_sum : ∑ i : Fin n, u i = 0) (hn3 : 3 < n) :
    ∀ m : ℕ, m ≤ n - 3 →
      ∃ (L : List (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℝ),
        L.Nodup ∧ L.length = m ∧ A.card = n - m ∧
        (∀ i, i ∈ L ↔ i ∉ A) ∧
        (∀ r ≤ m, ‖((L.take r).map u).sum‖ < 2) ∧
        (∀ i ∈ A, 0 ≤ w i ∧ w i ≤ 1) ∧
        (∑ i ∈ A, w i • u i = 0) ∧
        (∑ i ∈ A, w i = ((n - m : ℕ) : ℝ) - 2) := by
  classical
  intro m
  induction m with
  | zero =>
      intro _
      let r : ℝ := ((n : ℝ) - 2) / (n : ℝ)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      refine ⟨[], Finset.univ, fun _ ↦ r, List.nodup_nil, rfl, by simp,
        fun i ↦ by simp, fun r₀ hr₀ ↦ by
          have : r₀ = 0 := by omega
          subst this; simp,
        fun _ _ ↦ ⟨div_nonneg (by linarith) (le_of_lt hn_pos),
          (div_le_one hn_pos).mpr (by linarith)⟩,
        by simp only [← Finset.smul_sum, hu_sum, smul_zero], ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.sub_zero]
      dsimp [r]; field_simp
  | succ m ih =>
      intro hm
      obtain ⟨L, A, w, hnodup, hlen, hcard, hcompl_mem, hpref, hw, hw_vec, hw_sum⟩ :=
        ih (by omega)
      exact steinitz_prefix_step u hu_norm hu_sum m hm L A w hnodup hlen hcard
        hcompl_mem hpref hw hw_vec hw_sum

/-- Two-dimensional Steinitz rearrangement lemma with strict bound `2`: any finite family of unit
vectors in `EuclideanSpace ℝ (Fin 2)` summing to `0` admits a permutation whose partial sums all
have Euclidean norm strictly less than `2`. -/
theorem steinitz_rearrangement_twoD {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin 2))
    (hu_norm : ∀ i : Fin n, ‖u i‖ = 1) (hu_sum : ∑ i : Fin n, u i = 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k : ℕ, k ≤ n →
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), u (σ j)‖ < 2 := by
  classical
  by_cases hn3 : n ≤ 3
  · interval_cases n
    · refine ⟨Equiv.refl _, fun k hk ↦ ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0; simp
    · exfalso
      have h0 : u 0 = 0 := by simpa using hu_sum
      have hn0 := hu_norm 0
      rw [h0, norm_zero] at hn0; norm_num at hn0
    · refine ⟨Equiv.refl _, fun k hk ↦ ?_⟩
      simp only [Equiv.refl_apply]
      interval_cases k
      · simp
      · have h1 : Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1) = {0} := by
          ext j; fin_cases j <;> simp
        rw [h1, Finset.sum_singleton, hu_norm 0]; norm_num
      · have h2 : Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 2) = Finset.univ := by
          ext j; fin_cases j <;> simp
        rw [h2, hu_sum, norm_zero]; norm_num
    · refine ⟨Equiv.refl _, fun k hk ↦ ?_⟩
      simp only [Equiv.refl_apply]
      interval_cases k
      · simp
      · have h1 : Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 1) = {0} := by
          ext j; fin_cases j <;> simp
        rw [h1, Finset.sum_singleton, hu_norm 0]; norm_num
      · have h2 : Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 2) = {0, 1} := by
          ext j; fin_cases j <;> simp
        have hsum3 : u 0 + u 1 + u 2 = 0 := by
          simpa [Fin.sum_univ_three, add_assoc] using hu_sum
        have heq : u 0 + u 1 = -u 2 := eq_neg_of_add_eq_zero_left hsum3
        have hpair : ∑ j ∈ ({0, 1} : Finset (Fin 3)), u j = u 0 + u 1 :=
          Finset.sum_pair (by decide)
        rw [h2, hpair, heq, norm_neg, hu_norm 2]; norm_num
      · have h3 : Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 3) = Finset.univ := by
          ext j; fin_cases j <;> simp
        rw [h3, hu_sum, norm_zero]; norm_num
  · push Not at hn3
    obtain ⟨L, A, w, hnodup, hlen, hcard3, hcompl_mem, hpref, hw, hw_vec, hw_sum⟩ :=
      exists_steinitz_prefix_chain u hu_norm hu_sum hn3 (n - 3) le_rfl
    have hA3 : A.card = 3 := by omega
    obtain ⟨a, b, c, hab, hac, hbc, hA_eq⟩ := Finset.card_eq_three.mp hA3
    have hS_eq : ((L.take (n - 3)).map u).sum = (L.map u).sum := by
      rw [← hlen, List.take_length]
    have hL_sum : (L.map u).sum = ∑ i ∈ Finset.univ \ A, u i := by
      have htoF : L.toFinset = Finset.univ \ A := by
        ext i; simp [List.mem_toFinset, hcompl_mem]
      rw [← List.sum_toFinset _ hnodup, htoF]
    have hS_lt2 : ‖(L.map u).sum‖ < 2 := by
      rw [← hS_eq]; exact hpref (n - 3) le_rfl
    have hS_abc : (L.map u).sum + (u a + u b + u c) = 0 := by
      rw [hL_sum, hA_eq]
      have hpart := Finset.sum_sdiff
        (Finset.subset_univ ({a, b, c} : Finset (Fin n))) (f := u)
      rw [hu_sum] at hpart
      have h3 : ∑ i ∈ ({a, b, c} : Finset (Fin n)), u i = u a + u b + u c := by
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; abel
      rw [h3] at hpart; exact hpart
    obtain ⟨x, y, z, hperm, hxy_lt2⟩ := exists_last_three_perm_lt_two (L.map u).sum
      u a b c (hu_norm a) (hu_norm b) (hu_norm c) hS_lt2 hS_abc
    have hxyz_in : x ∈ ({a, b, c} : Finset (Fin n)) ∧ y ∈ ({a, b, c} : Finset (Fin n)) ∧
        z ∈ ({a, b, c} : Finset (Fin n)) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by simp, by simp, by simp, hab, hac, hbc⟩
      · exact ⟨by simp, by simp, by simp, hac, hab, hbc.symm⟩
      · exact ⟨by simp, by simp, by simp, hab.symm, hbc, hac⟩
      · exact ⟨by simp, by simp, by simp, hbc, hab.symm, hac.symm⟩
      · exact ⟨by simp, by simp, by simp, hac.symm, hbc.symm, hab⟩
      · exact ⟨by simp, by simp, by simp, hbc.symm, hac.symm, hab.symm⟩
    rcases hxyz_in with ⟨hxA, hyA, hzA, hxy, hxz, hyz⟩
    have hx_not : x ∉ L := fun h ↦ (hcompl_mem x).mp h (hA_eq ▸ hxA)
    have hy_not : y ∉ L := fun h ↦ (hcompl_mem y).mp h (hA_eq ▸ hyA)
    have hz_not : z ∉ L := fun h ↦ (hcompl_mem z).mp h (hA_eq ▸ hzA)
    let L' : List (Fin n) := L ++ [x, y, z]
    have hnodup' : L'.Nodup := by
      dsimp [L']
      rw [List.nodup_append]
      refine ⟨hnodup, ?_, ?_⟩
      · simp [hxy, hxz, hyz]
      · intro u₀ hu₀ v₀ hv₀ heq; subst heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₀
        rcases hv₀ with rfl | rfl | rfl
        · exact hx_not hu₀
        · exact hy_not hu₀
        · exact hz_not hu₀
    have hlen' : L'.length = n := by simp [L']; omega
    have hinj : Function.Injective (fun j : Fin n ↦ L'[j.1]) := fun i j hEq ↦
      Fin.ext ((List.Nodup.getElem_inj_iff hnodup').mp hEq)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective (fun j : Fin n ↦ L'[j.1])
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
    refine ⟨σ, fun k hk ↦ ?_⟩
    dsimp [σ]
    rw [sum_filter_lt_eq_take L' u k hk hlen']
    by_cases hk_le : k ≤ n - 3
    · have htake : L'.take k = L.take k := List.take_append_of_le_length (by omega)
      rw [htake]; exact hpref k hk_le
    · have hcases : k = n - 2 ∨ k = n - 1 ∨ k = n := by omega
      rcases hcases with hk2 | hk1 | hkn
      · rw [hk2]
        have htake : L'.take (n - 2) = L ++ [x] := by
          have : n - 2 = L.length + 1 := by omega
          rw [this]; dsimp [L']; rw [List.take_append]; simp
        rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        exact hxy_lt2
      · rw [hk1]
        have htake : L'.take (n - 1) = L ++ [x, y] := by
          have : n - 1 = L.length + 2 := by omega
          rw [this]; dsimp [L']; rw [List.take_append]; simp
        have hsum_xy : (L.map u).sum + u x + u y = -u z := by
          have htot : (L.map u).sum + (u x + u y + u z) = 0 := by
            have : u x + u y + u z = u a + u b + u c := by
              rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> abel
            rw [this]; exact hS_abc
          rw [← add_assoc, ← add_assoc] at htot
          exact eq_neg_of_add_eq_zero_left htot
        rw [htake, List.map_append, List.sum_append, List.map_cons, List.map_singleton,
          List.sum_cons, List.sum_singleton, ← add_assoc, hsum_xy, norm_neg, hu_norm z]
        norm_num
      · have htake_all : L'.take k = L' := by
          have hlen_k : L'.length = k := hlen'.trans hkn.symm
          rw [← hlen_k, List.take_length]
        rw [htake_all]
        have hsum_xyz : (L'.map u).sum = 0 := by
          have h3 : u x + u y + u z = u a + u b + u c := by
            rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> abel
          simp only [L', List.map_append, List.sum_append, List.map_cons, List.sum_cons,
            List.map_nil, List.sum_nil, add_zero, ← add_assoc]
          calc (L.map u).sum + u x + u y + u z
              = (L.map u).sum + (u x + u y + u z) := by abel
            _ = (L.map u).sum + (u a + u b + u c) := by rw [h3]
            _ = 0 := hS_abc
        rw [hsum_xyz, norm_zero]; norm_num

end Steinitz

end Papers.arxiv_2408_02517

