module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, W. Stephen Wilson, "The
   cohomology of the connective spectra for {K}-theory revisited", arXiv:2401.06615,
   https://arxiv.org/abs/2401.06615. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06615.Defs

/-!
# Thom Monomial Order and Leading-Term Lemma on $H^*(MO)$

Defines Thom's monomial order on `ℕ →₀ ℕ`, proves homogeneity and variable-bound properties for
`symmSteenrodSq`, and proves Thom's leading-term lemma (`lemma_thom`).

## Main declarations

- Order & words: `thomWeight`, `thomMonoLT`, `thomMonoLT_irrefl`, `thomMonoLT_trans`,
  `thomMonoLT_trichotomous`, `thomMonoLT_add_left`, `exists_max_thomMonoLT`, `thom_example_w4_lt`,
  `wordMonom`, `symmToMv_symmWWord`, `thomWeight_wordMonom`, `wordMonom_injective_of_admissible`.
- Homogeneity & Lemma `thom`: `IsThomHomogeneous`, `isThomHomogeneous_symmSteenrodSq`,
  `isThomHomogeneous_thomWord_thomClass`, `thomRemainder`, `lemma_thom`,
  `isThomHomogeneous_thomRemainder`, `thomMonoLT_thomRemainder`,
  `coeff_wordMonom_thomWord_thomClass`, `coeff_eq_zero_of_thomMonoLT`.

## Source correspondence (`final.tex:444-458`, `arXiv:2401.06615`)

- Monomial order (`final.tex:444-449`): `thomWeight`, `thomMonoLT`, `thom_example_w4_lt`.
- Lemma `\label{thom}` (`final.tex:451-458`): `thomRemainder`, `lemma_thom`,
  `isThomHomogeneous_thomRemainder`, `thomMonoLT_thomRemainder`.

## Formalization Notes: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2401_06615
open AlgebraicTopology PaperLib.AlgebraicTopology MvPolynomial DirectSum

/-! ### Thom Monomial Weight and Order -/

/-- Cohomological weight of `μ : ℕ →₀ ℕ`, where variable `r` corresponds to $w_{r+1}$. -/
def thomWeight (μ : ℕ →₀ ℕ) : ℕ := Finsupp.weight (fun r ↦ r + 1) μ
/-- Definitional unfolding of `thomWeight`. -/
lemma thomWeight_def (μ : ℕ →₀ ℕ) :
    thomWeight μ = Finsupp.weight (fun r ↦ r + 1) μ := by rw [thomWeight]
/-- The weight of `0` is `0`. -/
@[simp, grind =] theorem thomWeight_zero : thomWeight 0 = 0 := by rw [thomWeight_def, map_zero]
/-- The weight of `Finsupp.single r k` ($w_{r+1}^k$) is `k * (r + 1)`. -/
@[simp, grind =] theorem thomWeight_single (r k : ℕ) :
    thomWeight (Finsupp.single r k) = k * (r + 1) := by
  rw [thomWeight_def, Finsupp.weight_single, smul_eq_mul]
/-- Additivity of `thomWeight` under monomial multiplication (`+`). -/
@[simp, grind =] theorem thomWeight_add (μ ν : ℕ →₀ ℕ) :
    thomWeight (μ + ν) = thomWeight μ + thomWeight ν := by
  rw [thomWeight_def, map_add, thomWeight_def, thomWeight_def]
/-- `thomWeight` commutes with finite sums. -/
theorem thomWeight_sum {ι : Type*} (s : Finset ι) (f : ι → (ℕ →₀ ℕ)) :
    thomWeight (∑ i ∈ s, f i) = ∑ i ∈ s, thomWeight (f i) := by
  rw [thomWeight_def, map_sum]; simp only [thomWeight_def]
/-- Any variable `r` with `μ r ≠ 0` satisfies `r + 1 ≤ thomWeight μ`. -/
theorem le_thomWeight_of_ne_zero {μ : ℕ →₀ ℕ} {r : ℕ} (hr : μ r ≠ 0) : r + 1 ≤ thomWeight μ :=
  thomWeight_def μ ▸ Finsupp.le_weight_of_ne_zero' (w := fun i ↦ i + 1) hr
/-- `thomWeight μ = 0` if and only if `μ = 0`. -/
@[simp, grind =] theorem thomWeight_eq_zero_iff (μ : ℕ →₀ ℕ) : thomWeight μ = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun r ↦ ?_, fun h ↦ h ▸ thomWeight_zero⟩
  by_contra hr; have := le_thomWeight_of_ne_zero hr; omega

/-- Thom's strict monomial order on `ℕ →₀ ℕ`: first by weight `thomWeight`, then by
reverse-lexicographic comparison on exponents (largest `r` where `μ r ≠ ν r`). -/
def thomMonoLT (μ ν : ℕ →₀ ℕ) : Prop :=
  thomWeight μ < thomWeight ν ∨
    (thomWeight μ = thomWeight ν ∧ ∃ k : ℕ, μ k < ν k ∧ ∀ j : ℕ, k < j → μ j = ν j)
/-- Definitional unfolding of `thomMonoLT`. -/
lemma thomMonoLT_iff (μ ν : ℕ →₀ ℕ) :
    thomMonoLT μ ν ↔ thomWeight μ < thomWeight ν ∨
      (thomWeight μ = thomWeight ν ∧ ∃ k : ℕ, μ k < ν k ∧ ∀ j : ℕ, k < j → μ j = ν j) := by
  rw [thomMonoLT]
/-- Irreflexivity of `thomMonoLT`. -/
theorem thomMonoLT_irrefl (μ : ℕ →₀ ℕ) : ¬ thomMonoLT μ μ := by
  rw [thomMonoLT_iff]; rintro (h | ⟨_, _, h, _⟩) <;> exact Nat.lt_irrefl _ h
/-- Simplification of `thomMonoLT μ μ`. -/
@[simp] theorem thomMonoLT_self_iff (μ : ℕ →₀ ℕ) : thomMonoLT μ μ ↔ False :=
  iff_false_intro (thomMonoLT_irrefl μ)
/-- `0` is strictly smaller than every nonzero monomial in `thomMonoLT`. -/
@[simp] theorem thomMonoLT_zero_iff (ν : ℕ →₀ ℕ) : thomMonoLT 0 ν ↔ ν ≠ 0 := by
  rw [thomMonoLT_iff, thomWeight_zero]
  refine ⟨fun h ↦ ?_, fun h ↦
    Or.inl (Nat.pos_of_ne_zero fun h0 ↦ h ((thomWeight_eq_zero_iff ν).mp h0))⟩
  rintro rfl; rcases h with h | ⟨_, _, h, _⟩ <;> exact Nat.lt_irrefl 0 h
/-- No monomial is strictly smaller than `0` in `thomMonoLT`. -/
@[simp] theorem thomMonoLT_zero_right_iff (μ : ℕ →₀ ℕ) : thomMonoLT μ 0 ↔ False := by
  rw [iff_false, thomMonoLT_iff, thomWeight_zero]
  rintro (h | ⟨_, _, h, _⟩) <;> exact Nat.not_lt_zero _ h

/-- Transitivity of `thomMonoLT`. -/
theorem thomMonoLT_trans {μ ν ρ : ℕ →₀ ℕ} (h₁ : thomMonoLT μ ν) (h₂ : thomMonoLT ν ρ) :
    thomMonoLT μ ρ := by
  rw [thomMonoLT_iff] at h₁ h₂ ⊢
  rcases h₁ with hw₁ | ⟨hw₁, k₁, hk₁, ht₁⟩
  · rcases h₂ with hw₂ | ⟨hw₂, _⟩ <;> exact Or.inl (by omega)
  · rcases h₂ with hw₂ | ⟨hw₂, k₂, hk₂, ht₂⟩
    · exact Or.inl (hw₁ ▸ hw₂)
    · refine Or.inr ⟨hw₁.trans hw₂, ?_⟩
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact ⟨k₂, ht₁ k₂ hlt ▸ hk₂, fun j hj ↦ (ht₁ j (hlt.trans hj)).trans (ht₂ j hj)⟩
      · exact ⟨k₁, hk₁.trans hk₂, fun j hj ↦ (ht₁ j hj).trans (ht₂ j hj)⟩
      · exact ⟨k₁, ht₂ k₁ hgt ▸ hk₁, fun j hj ↦ (ht₁ j hj).trans (ht₂ j (hgt.trans hj))⟩
/-- Asymmetry of `thomMonoLT`. -/
theorem thomMonoLT_asymm {μ ν : ℕ →₀ ℕ} (h : thomMonoLT μ ν) : ¬ thomMonoLT ν μ :=
  fun h' ↦ thomMonoLT_irrefl μ (thomMonoLT_trans h h')
/-- `thomMonoLT` implies `thomWeight μ ≤ thomWeight ν`. -/
theorem thomMonoLT_weight_le {μ ν : ℕ →₀ ℕ} (h : thomMonoLT μ ν) :
    thomWeight μ ≤ thomWeight ν := by
  rw [thomMonoLT_iff] at h; rcases h with h | ⟨h, _⟩ <;> omega
/-- Trichotomy of `thomMonoLT` on `ℕ →₀ ℕ`. -/
theorem thomMonoLT_trichotomous (μ ν : ℕ →₀ ℕ) : thomMonoLT μ ν ∨ μ = ν ∨ thomMonoLT ν μ := by
  rcases lt_trichotomy (thomWeight μ) (thomWeight ν) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · by_cases hEq : μ = ν
    · exact Or.inr (Or.inl hEq)
    · classical
      let S : Finset ℕ := (μ.support ∪ ν.support).filter fun j ↦ μ j ≠ ν j
      have memS : ∀ j, μ j ≠ ν j → j ∈ S := fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_union.mpr (by_cases
          (fun hμ : μ j = 0 ↦ Or.inr (Finsupp.mem_support_iff.mpr fun hν ↦ hj (hμ.trans hν.symm)))
          (fun hμ ↦ Or.inl (Finsupp.mem_support_iff.mpr hμ))), hj⟩
      have hS : S.Nonempty := let ⟨j, hj⟩ := DFunLike.ne_iff.mp hEq; ⟨j, memS j hj⟩
      have htail : ∀ j, S.max' hS < j → μ j = ν j := fun j hj ↦ by_contra fun hn ↦
        absurd (Finset.le_max' S j (memS j hn)) (not_le_of_gt hj)
      rcases lt_or_gt_of_ne (Finset.mem_filter.mp (Finset.max'_mem S hS)).2 with hlt' | hgt'
      · exact Or.inl (Or.inr ⟨heq, S.max' hS, hlt', htail⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, S.max' hS, hgt', fun j hj ↦ (htail j hj).symm⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))
/-- Left translation invariance of `thomMonoLT` under `+`. -/
theorem thomMonoLT_add_left (ρ : ℕ →₀ ℕ) {μ ν : ℕ →₀ ℕ} (h : thomMonoLT μ ν) :
    thomMonoLT (ρ + μ) (ρ + ν) := by
  rw [thomMonoLT_iff] at h ⊢; simp only [thomWeight_add]
  rcases h with hlt | ⟨heq, k, hk, ht⟩
  · exact Or.inl (Nat.add_lt_add_left hlt _)
  · exact Or.inr ⟨congrArg _ heq, k, by simp [hk], fun j hj ↦ by simp [ht j hj]⟩
/-- Right translation invariance of `thomMonoLT` under `+`. -/
theorem thomMonoLT_add_right {μ ν : ℕ →₀ ℕ} (h : thomMonoLT μ ν) (ρ : ℕ →₀ ℕ) :
    thomMonoLT (μ + ρ) (ν + ρ) := by simpa only [add_comm _ ρ] using thomMonoLT_add_left ρ h
/-- Strict monotonicity of `+` in both arguments for `thomMonoLT`. -/
theorem thomMonoLT_add {μ₁ μ₂ ν₁ ν₂ : ℕ →₀ ℕ} (h₁ : thomMonoLT μ₁ ν₁)
    (h₂ : thomMonoLT μ₂ ν₂) : thomMonoLT (μ₁ + μ₂) (ν₁ + ν₂) :=
  thomMonoLT_trans (thomMonoLT_add_right h₁ μ₂) (thomMonoLT_add_left ν₁ h₂)
/-- Equal-weight monomials compare by `thomMonoLT` when all variables of `μ` are `< k` and `ν`
contains a variable `≥ k`. -/
theorem thomMonoLT_of_weight_eq_of_vars_lt {μ ν : ℕ →₀ ℕ} {k : ℕ}
    (hw : thomWeight μ = thomWeight ν)
    (hμ : ∀ r, μ r ≠ 0 → r < k) (hν : ∃ r, k ≤ r ∧ ν r ≠ 0) : thomMonoLT μ ν := by
  rw [thomMonoLT_iff]; right; refine ⟨hw, ?_⟩
  obtain ⟨r₀, hkr₀, hr₀⟩ := hν
  have hne : ν.support.Nonempty := ⟨r₀, Finsupp.mem_support_iff.mpr hr₀⟩
  have hkm : k ≤ ν.support.max' hne :=
    le_trans hkr₀ (Finset.le_max' ν.support r₀ (Finsupp.mem_support_iff.mpr hr₀))
  refine ⟨ν.support.max' hne, ?_, fun j hj ↦ ?_⟩
  · rw [by_contra fun h ↦ absurd (hμ _ h) (not_lt_of_ge hkm)]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem ν.support hne))
  · rw [by_contra fun h ↦ absurd (hμ j h) (by omega),
      Finsupp.notMem_support_iff.mp fun hm ↦ absurd (Finset.le_max' _ j hm) (by omega)]
/-- Every nonempty finite set of monomials admits a maximum in `thomMonoLT`. -/
theorem exists_max_thomMonoLT (S : Finset (ℕ →₀ ℕ)) (hS : S.Nonempty) :
    ∃ μ ∈ S, ∀ ν ∈ S, ν ≠ μ → thomMonoLT ν μ := by
  classical
  induction S using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_singleton_self a, fun _ hν h ↦ absurd (Finset.mem_singleton.mp hν) h⟩
    · obtain ⟨μ, hμ, hmax⟩ := ih hs
      rcases thomMonoLT_trichotomous a μ with hlt | rfl | hgt
      · refine ⟨μ, Finset.mem_insert_of_mem hμ, fun ν hν hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hν with rfl | hνs <;> [exact hlt; exact hmax ν hνs hne]
      · exact (ha hμ).elim
      · refine ⟨a, Finset.mem_insert_self a s, fun ν hν hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hν with rfl | hνs
        · exact (hne rfl).elim
        · exact if h : ν = μ then h ▸ hgt else thomMonoLT_trans (hmax ν hνs h) hgt

/-! ### Admissible Word Monomials and Thom Homogeneity -/

/-- The `ℕ →₀ ℕ` monomial corresponding to `symmWWord I` (`w_{i₁} ⋯ w_{iₖ}`). -/
def wordMonom (I : List ℕ) : ℕ →₀ ℕ :=
  (I.map fun i ↦ if 0 < i then Finsupp.single (i - 1) 1 else 0).sum
/-- Definitional unfolding of `wordMonom`. -/
lemma wordMonom_def (I : List ℕ) :
    wordMonom I = (I.map fun i ↦ if 0 < i then Finsupp.single (i - 1) 1 else 0).sum := by
  rw [wordMonom]
/-- `wordMonom [] = 0`. -/
@[simp, grind =] theorem wordMonom_nil : wordMonom [] = 0 := by
  rw [wordMonom_def, List.map_nil, List.sum_nil]
/-- Cons recursion for `wordMonom`. -/
@[simp, grind =] theorem wordMonom_cons (i : ℕ) (I : List ℕ) :
    wordMonom (i :: I) = (if 0 < i then Finsupp.single (i - 1) 1 else 0) + wordMonom I := by
  rw [wordMonom_def, List.map_cons, List.sum_cons, wordMonom_def]
/-- Cons evaluation of `wordMonom` at a positive entry. -/
theorem wordMonom_cons_of_pos {i : ℕ} (hi : 0 < i) (I : List ℕ) :
    wordMonom (i :: I) = Finsupp.single (i - 1) 1 + wordMonom I := by
  rw [wordMonom_cons, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
/-- Cons evaluation of `wordMonom` at `0`. -/
theorem wordMonom_cons_zero (I : List ℕ) : wordMonom (0 :: I) = wordMonom I := by simp
/-- Concatenation of multi-indices corresponds to monomial addition under `wordMonom`. -/
@[simp, grind =] theorem wordMonom_append (I J : List ℕ) :
    wordMonom (I ++ J) = wordMonom I + wordMonom J := by simp [wordMonom_def]
/-- Thom's concrete monomial order example ($w_4 < w_4 w_1^2 < w_4 w_2 w_1 < w_4 w_3$). -/
theorem thom_example_w4_lt : thomMonoLT (wordMonom [4]) (wordMonom [4, 1, 1]) ∧
    thomMonoLT (wordMonom [4, 1, 1]) (wordMonom [4, 2, 1]) ∧
    thomMonoLT (wordMonom [4, 2, 1]) (wordMonom [4, 3]) := by
  refine ⟨Or.inl (by simp), Or.inl (by simp), Or.inr ⟨by simp, 2, by simp, fun j hj ↦ ?_⟩⟩
  simp [Finsupp.single_apply]; split_ifs <;> omega
/-- `symmToMv` maps `symmWWord I` to `MvPolynomial.monomial (wordMonom I) 1`. -/
@[simp, grind =] theorem symmToMv_symmWWord (I : List ℕ) :
    symmToMv (symmWWord I) = MvPolynomial.monomial (wordMonom I) 1 := by
  induction I with
  | nil => simp
  | cons i I' ih =>
    rw [symmWWord_cons, map_mul, ih, wordMonom_cons]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [symmToMv_symmW_of_pos hi, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
/-- The Thom weight of `wordMonom I` equals `multiIndexDegree I`. -/
@[simp, grind =] theorem thomWeight_wordMonom (I : List ℕ) :
    thomWeight (wordMonom I) = multiIndexDegree I := by
  induction I with
  | nil => simp
  | cons i I' ih =>
    rw [wordMonom_cons, multiIndexDegree_cons]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [ih]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, thomWeight_add, thomWeight_single, one_mul,
        Nat.sub_add_cancel hi, ih]

private lemma wordMonom_ne_zero_mem : ∀ J : List ℕ, ∀ {r : ℕ}, wordMonom J r ≠ 0 → r + 1 ∈ J
  | [], _, hr => by simp at hr
  | x :: J', r, hr => by
    rw [wordMonom_cons, Finsupp.coe_add, Pi.add_apply] at hr; split_ifs at hr with hx
    · rw [Finsupp.single_apply] at hr; split_ifs at hr with hrx
      · subst hrx; rw [Nat.sub_add_cancel hx]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (wordMonom_ne_zero_mem J' (by rwa [zero_add] at hr))
    · exact List.mem_cons_of_mem x
        (wordMonom_ne_zero_mem J' (by rwa [Finsupp.coe_zero, Pi.zero_apply, zero_add] at hr))
private lemma mem_lt_head_of_admissible {a : ℕ} {I' : List ℕ}
    (hI : IsAdmissibleMultiIndex 2 (a :: I')) : ∀ x ∈ I', x < a := by
  induction I' generalizing a with
  | nil => simp
  | cons b I'' ih =>
    obtain ⟨_, _, hstep, hadm⟩ := (isAdmissibleMultiIndex_cons_cons_iff 2 a b I'').mp hI
    have hb : 0 < b := ((isAdmissibleMultiIndex_iff 2 (b :: I'')).mp hadm).1 b List.mem_cons_self
    have h2ba : 2 * b ≤ a := (isAdmissibleStep_iff 2 a b).mp hstep
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx' <;>
      [omega; exact lt_trans (ih hadm x hx') (by omega)]
/-- Injectivity of `wordMonom` on Cartan–Serre $2$-admissible multi-indices. -/
theorem wordMonom_injective_of_admissible {I J : AdmissibleSqIndex}
    (h : wordMonom I.1 = wordMonom J.1) : I = J := by
  have hpos : ∀ {x L}, IsAdmissibleMultiIndex 2 (x :: L) → 0 < x :=
    fun hL ↦ ((isAdmissibleMultiIndex_iff 2 _).mp hL).1 _ List.mem_cons_self
  have hnil : ∀ (b : ℕ) (L : List ℕ), IsAdmissibleMultiIndex 2 (b :: L) →
      wordMonom (b :: L) ≠ 0 := fun b L hL h0 ↦ by
    have hz := DFunLike.congr_fun h0 (b - 1)
    rw [wordMonom_cons_of_pos (hpos hL)] at hz; simp at hz
  have headLe : ∀ {x y Lx Ly}, IsAdmissibleMultiIndex 2 (x :: Lx) →
      IsAdmissibleMultiIndex 2 (y :: Ly) → wordMonom (x :: Lx) = wordMonom (y :: Ly) → x ≤ y := by
    intro x y Lx Ly hLx hLy hEq
    rcases List.mem_cons.mp (wordMonom_ne_zero_mem (y :: Ly) (r := x - 1)
      (by rw [← hEq, wordMonom_cons_of_pos (hpos hLx)]; simp)) with hxy | htail
    · omega
    · exact Nat.le_of_lt (by simpa [Nat.sub_add_cancel (hpos hLx)] using
        mem_lt_head_of_admissible hLy _ htail)
  have tail : ∀ {x L}, IsAdmissibleMultiIndex 2 (x :: L) → IsAdmissibleMultiIndex 2 L := by
    rintro x (_ | ⟨y, L'⟩) hm <;> [exact isAdmissibleMultiIndex_nil 2;
      exact ((isAdmissibleMultiIndex_cons_cons_iff 2 x y L').mp hm).2.2.2]
  suffices key : ∀ L₁ L₂, IsAdmissibleMultiIndex 2 L₁ → IsAdmissibleMultiIndex 2 L₂ →
      wordMonom L₁ = wordMonom L₂ → L₁ = L₂ from Subtype.ext (key I.1 J.1 I.2 J.2 h)
  intro L₁; induction L₁ with
  | nil => rintro (_ | ⟨b, L₂'⟩) _ hL₂ hEq <;> [rfl; exact absurd hEq.symm (hnil b L₂' hL₂)]
  | cons a L₁' ih =>
    rintro (_ | ⟨b, L₂'⟩) hL₁ hL₂ hEq
    · exact absurd hEq (hnil a L₁' hL₁)
    · obtain rfl : a = b := le_antisymm (headLe hL₁ hL₂ hEq) (headLe hL₂ hL₁ hEq.symm)
      have ha := hpos hL₁; rw [wordMonom_cons_of_pos ha, wordMonom_cons_of_pos ha] at hEq
      exact congrArg (a :: ·) (ih L₂' (tail hL₁) (tail hL₂) (add_left_cancel hEq))

/-- Predicate asserting `f : TauCeti.SymmetricFunction (ZMod 2)` is homogeneous of weight `d`. -/
def IsThomHomogeneous (d : ℕ) (f : TauCeti.SymmetricFunction (ZMod 2)) : Prop :=
  ∀ μ ∈ (symmToMv f).support, thomWeight μ = d
/-- Definitional unfolding of `IsThomHomogeneous`. -/
lemma isThomHomogeneous_iff (d : ℕ) (f : TauCeti.SymmetricFunction (ZMod 2)) :
    IsThomHomogeneous d f ↔ ∀ μ ∈ (symmToMv f).support, thomWeight μ = d := by
  rw [IsThomHomogeneous]
/-- `0` is Thom-homogeneous of every weight `d`. -/
@[simp] theorem isThomHomogeneous_zero (d : ℕ) : IsThomHomogeneous d 0 := by
  rw [isThomHomogeneous_iff, map_zero, MvPolynomial.support_zero]; intro μ hμ; simp at hμ
/-- `1` is Thom-homogeneous of weight `0`. -/
@[simp] theorem isThomHomogeneous_one : IsThomHomogeneous 0 1 := by
  rw [isThomHomogeneous_iff, map_one, MvPolynomial.support_one]
  intro μ hμ; rw [Finset.mem_singleton.mp hμ, thomWeight_zero]
/-- Addition preserves `IsThomHomogeneous d`. -/
theorem IsThomHomogeneous.add {d : ℕ} {f g : TauCeti.SymmetricFunction (ZMod 2)}
    (hf : IsThomHomogeneous d f) (hg : IsThomHomogeneous d g) : IsThomHomogeneous d (f + g) := by
  classical
  rw [isThomHomogeneous_iff] at hf hg ⊢; intro μ hμ; rw [map_add] at hμ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h <;>
    [exact hf μ h; exact hg μ h]
/-- Finite sums preserve `IsThomHomogeneous d`. -/
theorem IsThomHomogeneous.sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → TauCeti.SymmetricFunction (ZMod 2)) (hf : ∀ i ∈ s, IsThomHomogeneous d (f i)) :
    IsThomHomogeneous d (∑ i ∈ s, f i) := by
  classical
  rw [isThomHomogeneous_iff]; intro μ hμ; rw [map_sum] at hμ
  obtain ⟨i, hi, hμi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ)
  exact (isThomHomogeneous_iff d (f i)).mp (hf i hi) μ hμi
/-- Scalar multiplication preserves `IsThomHomogeneous d`. -/
theorem IsThomHomogeneous.smul {d : ℕ} (c : ZMod 2)
    {f : TauCeti.SymmetricFunction (ZMod 2)} (hf : IsThomHomogeneous d f) :
    IsThomHomogeneous d (c • f) := by
  rw [isThomHomogeneous_iff] at hf ⊢; intro μ hμ; rw [map_smul] at hμ
  exact hf μ (MvPolynomial.support_smul hμ)
/-- Negation preserves `IsThomHomogeneous d`. -/
theorem IsThomHomogeneous.neg {d : ℕ} {f : TauCeti.SymmetricFunction (ZMod 2)}
    (hf : IsThomHomogeneous d f) : IsThomHomogeneous d (-f) :=
  neg_one_smul (ZMod 2) f ▸ hf.smul (-1)
/-- Subtraction preserves `IsThomHomogeneous d`. -/
theorem IsThomHomogeneous.sub {d : ℕ} {f g : TauCeti.SymmetricFunction (ZMod 2)}
    (hf : IsThomHomogeneous d f) (hg : IsThomHomogeneous d g) : IsThomHomogeneous d (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg
/-- Multiplication adds weights under `IsThomHomogeneous`. -/
theorem IsThomHomogeneous.mul {d₁ d₂ : ℕ} {f g : TauCeti.SymmetricFunction (ZMod 2)}
    (hf : IsThomHomogeneous d₁ f) (hg : IsThomHomogeneous d₂ g) :
    IsThomHomogeneous (d₁ + d₂) (f * g) := by
  classical
  rw [isThomHomogeneous_iff] at hf hg ⊢; intro μ hμ; rw [map_mul] at hμ
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
  rw [thomWeight_add, hf μ₁ hμ₁, hg μ₂ hμ₂]
/-- Every Stiefel–Whitney generator `symmW j` is Thom-homogeneous of weight `j`. -/
@[simp] theorem isThomHomogeneous_symmW (j : ℕ) : IsThomHomogeneous j (symmW j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [symmW_zero]; exact isThomHomogeneous_one
  · rw [isThomHomogeneous_iff, symmToMv_symmW_of_pos hj, MvPolynomial.support_X]
    intro μ hμ; rw [Finset.mem_singleton.mp hμ, thomWeight_single, one_mul, Nat.sub_add_cancel hj]
/-- Every `symmWWord I` is Thom-homogeneous of weight `multiIndexDegree I`. -/
@[simp] theorem isThomHomogeneous_symmWWord (I : List ℕ) :
    IsThomHomogeneous (multiIndexDegree I) (symmWWord I) := by
  classical
  rw [isThomHomogeneous_iff, symmToMv_symmWWord, MvPolynomial.support_monomial,
    ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
  intro μ hμ; rw [Finset.mem_singleton.mp hμ, thomWeight_wordMonom]

private lemma toSymm_thomWord_cons (a : ℕ) (L : List ℕ) :
    (thomWord (a :: L) thomClass).toSymm = ∑ t ∈ Finset.range (a + 1),
      symmW (a - t) * symmSteenrodSq t (thomWord L thomClass).toSymm := by
  classical
  have toSymm_sum : ∀ (s : Finset ℕ) (g : ℕ → SymmetricThom),
      (∑ i ∈ s, g i).toSymm = ∑ i ∈ s, (g i).toSymm := fun s g ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert x s' hx ih => simp [Finset.sum_insert hx, ih]
  have hu : thomWord L thomClass = thomMul (thomWord L thomClass).toSymm thomClass :=
    SymmetricThom.ext (by rw [toSymm_thomMul, toSymm_thomClass, mul_one])
  rw [thomWord_cons]; conv_lhs => rw [hu]
  rw [thomSq_thomMul_thomClass, toSymm_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by simp only [toSymm_thomMul, toSymm_thomClass, mul_one]
private lemma symmSteenrodSq_one_eq (a : ℕ) :
    symmSteenrodSq a (1 : TauCeti.SymmetricFunction (ZMod 2)) = if a = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rw [← symmW_zero, symmSteenrodSq_symmW_gt ha, ite_eq_right_iff.mpr fun h ↦ absurd h ha.ne']
private lemma symm_as_sum_monomial (f : TauCeti.SymmetricFunction (ZMod 2)) :
    f = ∑ μ ∈ (symmToMv f).support,
      (symmToMv f).coeff μ • symmToMv.symm (MvPolynomial.monomial μ 1) := by
  apply symmToMv.injective; rw [map_sum]
  conv_lhs => rw [MvPolynomial.as_sum (p := symmToMv f)]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [map_smul, AlgEquiv.apply_symm_apply, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
private lemma symmToMv_symm_monomial_eq_prod (μ : ℕ →₀ ℕ) :
    symmToMv.symm (MvPolynomial.monomial μ 1) = μ.prod fun r k ↦ symmW (r + 1) ^ k := by
  rw [MvPolynomial.monic_monomial_eq, map_finsuppProd]
  exact Finset.prod_congr rfl fun r _ ↦ by dsimp only; rw [map_pow, symmToMv_symm_X]
private lemma isThomHomogeneous_symmSteenrodSq_symmW (j a : ℕ) :
    IsThomHomogeneous (j + a) (symmSteenrodSq a (symmW j)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [symmW_zero, symmSteenrodSq_one_eq]; split_ifs with ha
    · subst ha; exact isThomHomogeneous_one
    · exact isThomHomogeneous_zero _
  · rcases lt_or_ge j a with hlt | hle
    · rw [symmSteenrodSq_symmW_gt hlt]; exact isThomHomogeneous_zero _
    · rw [symmSteenrodSq_symmW hj hle]; refine IsThomHomogeneous.sum _ _ fun t ht ↦ ?_
      have hta : t ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      exact (by omega : (a - t) + (j + t) = j + a) ▸
        ((isThomHomogeneous_symmW _).mul (isThomHomogeneous_symmW _)).smul _

/-- `symmSteenrodSq a` raises Thom weight by `a`. -/
theorem isThomHomogeneous_symmSteenrodSq {d : ℕ} (a : ℕ)
    {f : TauCeti.SymmetricFunction (ZMod 2)} (hf : IsThomHomogeneous d f) :
    IsThomHomogeneous (d + a) (symmSteenrodSq a f) := by
  have h1 : ∀ b, IsThomHomogeneous (0 + b) (symmSteenrodSq b 1) := fun b ↦ by
    rw [zero_add, symmSteenrodSq_one_eq]; split_ifs with hb
    · subst hb; exact isThomHomogeneous_one
    · exact isThomHomogeneous_zero _
  have hmul : ∀ d₁ d₂ x y, (∀ b, IsThomHomogeneous (d₁ + b) (symmSteenrodSq b x)) →
      (∀ b, IsThomHomogeneous (d₂ + b) (symmSteenrodSq b y)) →
      ∀ b, IsThomHomogeneous ((d₁ + d₂) + b) (symmSteenrodSq b (x * y)) := by
    intro d₁ d₂ _ _ hx hy b; rw [symmSteenrodSq_mul]
    refine IsThomHomogeneous.sum _ _ fun i hi ↦ ?_
    have hib : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (by omega : (d₁ + i) + (d₂ + (b - i)) = (d₁ + d₂) + b) ▸ (hx i).mul (hy (b - i))
  have hpow : ∀ r k b, IsThomHomogeneous (k * (r + 1) + b)
      (symmSteenrodSq b (symmW (r + 1) ^ k)) := fun r k ↦ by
    induction k with
    | zero => simpa only [pow_zero, zero_mul] using h1
    | succ k ih =>
      intro b; rw [pow_succ]
      exact (by ring : k * (r + 1) + (r + 1) + b = (k + 1) * (r + 1) + b) ▸
        hmul _ _ _ _ ih (isThomHomogeneous_symmSteenrodSq_symmW (r + 1)) b
  have hmon : ∀ μ : ℕ →₀ ℕ, ∀ b : ℕ, IsThomHomogeneous (thomWeight μ + b)
      (symmSteenrodSq b (symmToMv.symm (MvPolynomial.monomial μ 1))) := fun μ ↦ by
    have hw : thomWeight μ = ∑ r ∈ μ.support, μ r * (r + 1) := by
      rw [thomWeight_def, Finsupp.weight_apply, Finsupp.sum]; simp [smul_eq_mul]
    rw [symmToMv_symm_monomial_eq_prod, Finsupp.prod, hw]
    classical
    induction μ.support using Finset.induction with
    | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using h1
    | insert r s hrs ih =>
      intro b; rw [Finset.sum_insert hrs, Finset.prod_insert hrs]
      exact hmul _ _ _ _ (hpow r (μ r)) ih b
  rw [symm_as_sum_monomial f, map_sum]
  refine IsThomHomogeneous.sum _ _ fun μ hμ ↦ ?_
  rw [map_smul, ← hf μ hμ]; exact (hmon μ a).smul _

/-- `(thomWord I thomClass).toSymm` is Thom-homogeneous of weight `multiIndexDegree I`. -/
@[simp] theorem isThomHomogeneous_thomWord_thomClass (I : List ℕ) :
    IsThomHomogeneous (multiIndexDegree I) (thomWord I thomClass).toSymm := by
  induction I with
  | nil => rw [thomWord_nil, toSymm_thomClass, multiIndexDegree_nil]; exact isThomHomogeneous_one
  | cons a I' ih =>
    rw [toSymm_thomWord_cons, multiIndexDegree_cons]
    refine IsThomHomogeneous.sum _ _ fun i hi ↦ ?_
    have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (by omega : (a - i) + (multiIndexDegree I' + i) = a + multiIndexDegree I') ▸
      (isThomHomogeneous_symmW (a - i)).mul (isThomHomogeneous_symmSteenrodSq i ih)

/-! ### Variable Bounds and Thom's Leading-Term Lemma -/

private lemma vars_le_of_symmW (m : ℕ) :
    ∀ μ ∈ (symmToMv (symmW m)).support, ∀ r, μ r ≠ 0 → r + 1 ≤ m := by
  intro μ hμ r hr; rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [symmW_zero, map_one, MvPolynomial.support_one, Finset.mem_singleton] at hμ
    subst hμ; exact absurd rfl hr
  · rw [symmToMv_symmW_of_pos hm, MvPolynomial.support_X, Finset.mem_singleton] at hμ
    subst hμ; rw [Finsupp.single_apply] at hr
    split_ifs at hr with h <;> [omega; exact absurd rfl hr]
private lemma vars_pred_of_mul {P : ℕ → Prop} {f g : TauCeti.SymmetricFunction (ZMod 2)}
    (hf : ∀ μ ∈ (symmToMv f).support, ∀ r, μ r ≠ 0 → P r)
    (hg : ∀ μ ∈ (symmToMv g).support, ∀ r, μ r ≠ 0 → P r) :
    ∀ μ ∈ (symmToMv (f * g)).support, ∀ r, μ r ≠ 0 → P r := by
  classical
  intro μ hμ r hr; rw [map_mul] at hμ
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
  rw [Finsupp.coe_add, Pi.add_apply] at hr
  exact if hr₁ : μ₁ r = 0 then hg μ₂ hμ₂ r (by rwa [hr₁, zero_add] at hr) else hf μ₁ hμ₁ r hr₁
private lemma vars_pred_of_sum {ι : Type*} {P : ℕ → Prop} (s : Finset ι)
    (f : ι → TauCeti.SymmetricFunction (ZMod 2))
    (hf : ∀ i ∈ s, ∀ μ ∈ (symmToMv (f i)).support, ∀ r, μ r ≠ 0 → P r) :
    ∀ μ ∈ (symmToMv (∑ i ∈ s, f i)).support, ∀ r, μ r ≠ 0 → P r := by
  classical
  intro μ hμ r hr; rw [map_sum] at hμ
  obtain ⟨i, hi, hμi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ)
  exact hf i hi μ hμi r hr

/-- For `1 ≤ j` and any `a : ℕ`, every variable `r` in `symmSteenrodSq a (symmW j)` satisfies
`r + 1 < 2 * j`. -/
theorem vars_lt_two_mul_of_symmSteenrodSq_symmW {a j : ℕ} (hj : 1 ≤ j) :
    ∀ μ ∈ (symmToMv (symmSteenrodSq a (symmW j))).support, ∀ r, μ r ≠ 0 → r + 1 < 2 * j := by
  have hW : ∀ m < 2 * j, ∀ μ ∈ (symmToMv (symmW m)).support, ∀ r, μ r ≠ 0 → r + 1 < 2 * j :=
    fun m hm μ hμ r hr ↦ lt_of_le_of_lt (vars_le_of_symmW m μ hμ r hr) hm
  rcases lt_trichotomy a j with hlt | rfl | hgt
  · rw [symmSteenrodSq_symmW hj (le_of_lt hlt)]
    refine vars_pred_of_sum _ _ fun t ht μ hμ r hr ↦ ?_
    have hta : t ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht); rw [map_smul] at hμ
    exact vars_pred_of_mul (hW (a - t) (by omega)) (hW (j + t) (by omega))
      μ (MvPolynomial.support_smul hμ) r hr
  · rw [symmSteenrodSq_symmW_self]; exact vars_pred_of_mul (hW a (by omega)) (hW a (by omega))
  · rw [symmSteenrodSq_symmW_gt hgt, map_zero, MvPolynomial.support_zero]; intro μ hμ; simp at hμ

/-- If every variable `r` of `f` satisfies `r + 1 ≤ b`, then every variable `r` of
`symmSteenrodSq t f` satisfies `r + 1 < 2 * b`. -/
theorem vars_lt_two_mul_of_symmSteenrodSq {b : ℕ} (t : ℕ)
    {f : TauCeti.SymmetricFunction (ZMod 2)}
    (hf : ∀ μ ∈ (symmToMv f).support, ∀ r, μ r ≠ 0 → r + 1 ≤ b) :
    ∀ μ ∈ (symmToMv (symmSteenrodSq t f)).support, ∀ r, μ r ≠ 0 → r + 1 < 2 * b := by
  let P : TauCeti.SymmetricFunction (ZMod 2) → Prop := fun g ↦
    ∀ a : ℕ, ∀ μ ∈ (symmToMv (symmSteenrodSq a g)).support, ∀ r, μ r ≠ 0 → r + 1 < 2 * b
  have h1 : P 1 := fun a μ hμ r hr ↦ by
    rw [symmSteenrodSq_one_eq] at hμ; split_ifs at hμ
    · rw [map_one, MvPolynomial.support_one, Finset.mem_singleton] at hμ
      subst hμ; exact absurd rfl hr
    · rw [map_zero, MvPolynomial.support_zero] at hμ; simp at hμ
  have hmul : ∀ x y, P x → P y → P (x * y) := fun x y hx hy a ↦ by
    rw [symmSteenrodSq_mul]
    exact vars_pred_of_sum _ _ fun i _ ↦ vars_pred_of_mul (hx i) (hy (a - i))
  have hmon : ∀ μ : ℕ →₀ ℕ, (∀ r, μ r ≠ 0 → r + 1 ≤ b) →
      P (symmToMv.symm (MvPolynomial.monomial μ 1)) := fun μ hμ ↦ by
    rw [symmToMv_symm_monomial_eq_prod, Finsupp.prod]
    refine Finset.prod_induction _ P hmul h1 fun s hs ↦ ?_
    have hs_lt : P (symmW (s + 1)) := fun a ν hν r hr ↦
      lt_of_lt_of_le (vars_lt_two_mul_of_symmSteenrodSq_symmW (Nat.succ_pos s) ν hν r hr)
        (Nat.mul_le_mul_left 2 (hμ s (Finsupp.mem_support_iff.mp hs)))
    induction μ s with
    | zero => simpa only [pow_zero] using h1
    | succ k ih => simpa only [pow_succ] using hmul _ _ ih hs_lt
  rw [symm_as_sum_monomial f, map_sum]
  refine vars_pred_of_sum _ _ fun ν hν μ hμ r hr ↦ ?_
  rw [map_smul, map_smul] at hμ
  exact hmon ν (hf ν hν) t μ (MvPolynomial.support_smul hμ) r hr

/-- Every variable `r` appearing in `(thomWord (i₁ :: I') thomClass).toSymm` for an admissible
word `i₁ :: I'` satisfies `r + 1 ≤ i₁`. -/
theorem vars_le_head_of_thomWord_thomClass {i₁ : ℕ} {I' : List ℕ}
    (hI : IsAdmissibleMultiIndex 2 (i₁ :: I')) :
    ∀ μ ∈ (symmToMv (thomWord (i₁ :: I') thomClass).toSymm).support,
      ∀ r, μ r ≠ 0 → r + 1 ≤ i₁ := by
  induction I' generalizing i₁ with
  | nil =>
    rw [thomWord_cons, thomWord_nil, thomSq_thomClass_eq, toSymm_thomMul, toSymm_thomClass,
      mul_one]; exact vars_le_of_symmW i₁
  | cons i₂ I'' ih =>
    obtain ⟨_, _, hstep, hadm⟩ := (isAdmissibleMultiIndex_cons_cons_iff 2 i₁ i₂ I'').mp hI
    have h2i₂ : 2 * i₂ ≤ i₁ := (isAdmissibleStep_iff 2 i₁ i₂).mp hstep
    have ih' := ih hadm; rw [toSymm_thomWord_cons]
    refine vars_pred_of_sum _ _ fun t ht ↦ ?_
    have hti₁ : t ≤ i₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    exact vars_pred_of_mul
      (fun μ₁ hμ₁ s hs ↦ le_trans (vars_le_of_symmW _ μ₁ hμ₁ s hs) (by omega))
      (fun μ₂ hμ₂ s hs ↦ le_trans
        (Nat.le_of_lt (vars_lt_two_mul_of_symmSteenrodSq t ih' μ₂ hμ₂ s hs)) h2i₂)

/-- Remainder term $\Delta = \mathrm{toSymm}(Sq^I U) - w_I$ in Thom's lemma. -/
def thomRemainder (I : AdmissibleSqIndex) : TauCeti.SymmetricFunction (ZMod 2) :=
  (thomWord I.1 thomClass).toSymm - symmWWord I.1
/-- Definitional unfolding of `thomRemainder`. -/
lemma thomRemainder_def (I : AdmissibleSqIndex) :
    thomRemainder I = (thomWord I.1 thomClass).toSymm - symmWWord I.1 := by
  rw [thomRemainder]
/-- `thomRemainder` vanishes on `[]`. -/
@[simp] theorem thomRemainder_nil : thomRemainder ⟨[], isAdmissibleMultiIndex_nil 2⟩ = 0 := by
  rw [thomRemainder_def, thomWord_nil, toSymm_thomClass, symmWWord_nil, sub_self]
/-- `thomRemainder` vanishes on any singleton admissible index `[a]`. -/
@[simp] theorem thomRemainder_singleton (a : ℕ) (ha : IsAdmissibleMultiIndex 2 [a]) :
    thomRemainder ⟨[a], ha⟩ = 0 := by
  rw [thomRemainder_def, thomWord_cons, thomWord_nil, thomSq_thomClass_eq, toSymm_thomMul,
    toSymm_thomClass, mul_one, symmWWord_cons, symmWWord_nil, mul_one, sub_self]
/-- Coefficient-ring form of Thom's lemma: `(thomWord I.1 thomClass).toSymm = w_I + Δ`. -/
theorem toSymm_thomWord_thomClass_eq (I : AdmissibleSqIndex) :
    (thomWord I.1 thomClass).toSymm = symmWWord I.1 + thomRemainder I := by
  rw [thomRemainder_def, add_sub_cancel]
/-- **Lemma `thom`**: for admissible $I$, $Sq^I(U) = U \cdot (w_I + \Delta)$. -/
theorem thomWord_thomClass_eq_symmWWord_add_thomRemainder (I : AdmissibleSqIndex) :
    thomWord I.1 thomClass = thomMul (symmWWord I.1 + thomRemainder I) thomClass := by
  apply SymmetricThom.ext
  rw [toSymm_thomMul, toSymm_thomClass, mul_one, toSymm_thomWord_thomClass_eq]
/-- Alias for `thomWord_thomClass_eq_symmWWord_add_thomRemainder`. -/
theorem lemma_thom (I : AdmissibleSqIndex) :
    thomWord I.1 thomClass = thomMul (symmWWord I.1 + thomRemainder I) thomClass :=
  thomWord_thomClass_eq_symmWWord_add_thomRemainder I
/-- `thomRemainder I` is Thom-homogeneous of weight `multiIndexDegree I.1`. -/
theorem isThomHomogeneous_thomRemainder (I : AdmissibleSqIndex) :
    IsThomHomogeneous (multiIndexDegree I.1) (thomRemainder I) :=
  thomRemainder_def I ▸
    (isThomHomogeneous_thomWord_thomClass I.1).sub (isThomHomogeneous_symmWWord I.1)

/-- Every monomial in `thomRemainder I` is strictly smaller than `wordMonom I.1` in
`thomMonoLT`. -/
theorem thomMonoLT_thomRemainder (I : AdmissibleSqIndex) :
    ∀ ν ∈ (symmToMv (thomRemainder I)).support, thomMonoLT ν (wordMonom I.1) := by
  classical
  obtain ⟨L, hL⟩ := I; induction L with
  | nil =>
    intro ν hν; rw [thomRemainder_nil, map_zero, MvPolynomial.support_zero] at hν; simp at hν
  | cons i₁ I' ih =>
    rcases I' with _ | ⟨i₂, I''⟩
    · intro ν hν; rw [thomRemainder_singleton, map_zero, MvPolynomial.support_zero] at hν
      simp at hν
    · obtain ⟨hi₁, _, hstep, hadm⟩ := (isAdmissibleMultiIndex_cons_cons_iff 2 i₁ i₂ I'').mp hL
      have h2i₂ : 2 * i₂ ≤ i₁ := (isAdmissibleStep_iff 2 i₁ i₂).mp hstep
      let J' : AdmissibleSqIndex := ⟨i₂ :: I'', hadm⟩
      have hrem : thomRemainder ⟨i₁ :: i₂ :: I'', hL⟩ = symmW i₁ * thomRemainder J' +
          ∑ t ∈ Finset.range i₁,
            symmW (i₁ - (t + 1)) * symmSteenrodSq (t + 1) (thomWord J'.1 thomClass).toSymm := by
        rw [thomRemainder_def, toSymm_thomWord_cons, Finset.sum_range_succ']
        simp only [Nat.sub_zero, symmSteenrodSq_zero_apply]
        rw [toSymm_thomWord_thomClass_eq J', mul_add, ← symmWWord_cons i₁ (i₂ :: I'')]
        simp only [add_comm _ 1]; abel
      intro ν hν; rw [hrem, map_add] at hν
      rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with hhead | htail
      · rw [map_mul, symmToMv_symmW_of_pos hi₁] at hhead
        obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hhead)
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hμ₁; subst hμ₁
        rw [wordMonom_cons_of_pos hi₁]
        exact thomMonoLT_add_left (Finsupp.single (i₁ - 1) 1) (ih hadm μ₂ hμ₂)
      · rw [map_sum] at htail
        obtain ⟨t, ht, hνt⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum htail)
        have hti₁ : t < i₁ := Finset.mem_range.mp ht
        refine thomMonoLT_of_weight_eq_of_vars_lt ?_ (fun r hr ↦ ?_)
          ⟨i₁ - 1, le_rfl, by rw [wordMonom_cons_of_pos hi₁]; simp⟩
        · rw [thomWeight_wordMonom]
          exact ((by rw [show J'.1 = i₂ :: I'' from rfl, multiIndexDegree_cons i₁]; omega :
              (i₁ - (t + 1)) + (multiIndexDegree J'.1 + (t + 1)) =
                multiIndexDegree (i₁ :: i₂ :: I'')) ▸
            (isThomHomogeneous_symmW _).mul (isThomHomogeneous_symmSteenrodSq _
              (isThomHomogeneous_thomWord_thomClass J'.1))) ν hνt
        · have hlt := vars_pred_of_mul (P := fun s ↦ s + 1 < i₁)
            (fun μ₁ hμ₁ s hs ↦ Nat.lt_of_le_of_lt (vars_le_of_symmW _ μ₁ hμ₁ s hs) (by omega))
            (fun μ₂ hμ₂ s hs ↦ lt_of_lt_of_le (vars_lt_two_mul_of_symmSteenrodSq (t + 1)
              (vars_le_head_of_thomWord_thomClass hadm) μ₂ hμ₂ s hs) h2i₂) ν hνt r hr
          omega
/-- Coefficient of `wordMonom I.1` in `symmToMv (thomWord I.1 thomClass).toSymm` is `1`. -/
@[simp] theorem coeff_wordMonom_thomWord_thomClass (I : AdmissibleSqIndex) :
    (symmToMv (thomWord I.1 thomClass).toSymm).coeff (wordMonom I.1) = 1 := by
  classical
  rw [toSymm_thomWord_thomClass_eq, map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
    Pi.add_apply, symmToMv_symmWWord, MvPolynomial.coeff_monomial,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, MvPolynomial.notMem_support_iff.mp
      fun hm ↦ thomMonoLT_irrefl _ (thomMonoLT_thomRemainder I _ hm), add_zero]
/-- Coefficients of `symmToMv (thomWord I.1 thomClass).toSymm` above `wordMonom I.1` vanish. -/
theorem coeff_eq_zero_of_thomMonoLT (I : AdmissibleSqIndex) {μ : ℕ →₀ ℕ}
    (hμ : thomMonoLT (wordMonom I.1) μ) :
    (symmToMv (thomWord I.1 thomClass).toSymm).coeff μ = 0 := by
  classical
  rw [toSymm_thomWord_thomClass_eq, map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
    Pi.add_apply, symmToMv_symmWWord, MvPolynomial.coeff_monomial]
  have hne : wordMonom I.1 ≠ μ := by rintro rfl; exact thomMonoLT_irrefl _ hμ
  rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_add, ← MvPolynomial.notMem_support_iff]
  intro hm; exact thomMonoLT_irrefl _ (thomMonoLT_trans hμ (thomMonoLT_thomRemainder I μ hm))

end Papers.arxiv_2401_06615
