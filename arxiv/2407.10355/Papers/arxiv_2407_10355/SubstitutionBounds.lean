module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, "On state complexity for
   subword-closed languages", arXiv:2407.10355, https://arxiv.org/abs/2407.10355. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10355.Defs
public import Papers.arxiv_2407_10355.Substitution
public import Papers.arxiv_2407_10355.SRE
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Count
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Section 3 (Part 2): State Complexity Bounds for Singular and Disjoint Substitutions

Formalization of Section 3 (`main.tex:851-998`) of Jérôme Guyot, *On state complexity for
subword-closed languages* (`arXiv:2407.10355`).

## Main definitions

- `singularSubstConjecture`: open Conjecture `conjecture_finale` (`main.tex:944-946`, as a `Prop`)

## Main results

- `isDownwardClosed_singleSubst`: singular substitution of downward-closed languages is downward
  closed
- `exists_psi_pair_of_disjoint`: Proposition `Psi_well_defined` (`main.tex:851`)
- `remark_plus_counterexample`: Remark `remark_plus` (`main.tex:870`)
- `psi_pair_ne_zero_of_ne_zero`: Remark `remark_non_empty` (`main.tex:876`)
- `quotientComplexity_singleSubst_le_of_disjoint` and
  `upperbound_replace_diff_empty_counterexample`: sharp Theorem `upperbound_replace_diff`
  (`main.tex:883`)
- `quotientComplexity_subst_le_of_pairwiseDisjoint`: Corollary (`main.tex:923`)
- `exists_psi_pair_of_atomProduct`: Lemma `psi for products` (`main.tex:950`)
- `quotientComplexity_singleSubst_atomProduct_le`: sharp Theorem `thm_productstate` (`main.tex:975`,
  with empty-`K` counterexample `upperbound_replace_diff_empty_counterexample`)
-/

public section

namespace Papers.arxiv_2407_10355

open scoped List

variable {α : Type*}

/-! ### Closure and helper lemmas for singular downward-closed substitutions -/

/-- `singleSubst a K 0 = 0`. -/
@[simp]
theorem singleSubst_zero [DecidableEq α] (a : α) (K : Language α) :
    singleSubst a K 0 = 0 := by
  ext z; simp [mem_singleSubst]

/-- `singleSubst a K 1 = 1`. -/
@[simp]
theorem singleSubst_one [DecidableEq α] (a : α) (K : Language α) :
    singleSubst a K 1 = 1 := by
  ext z
  simp only [mem_singleSubst, Language.mem_one]
  exact ⟨fun ⟨w, hw, hzw⟩ ↦ by subst hw; rwa [substWord_nil, Language.mem_one] at hzw,
    fun h ↦ ⟨[], rfl, by rw [substWord_nil, Language.mem_one]; exact h⟩⟩

/-- `singleSubst a K {w} = substWord (fun c ↦ if c = a then K else {[c]}) w`. -/
theorem singleSubst_singleton [DecidableEq α] (a : α) (K : Language α) (w : List α) :
    singleSubst a K ({w} : Language α) = substWord (fun c ↦ if c = a then K else {[c]}) w := by
  ext z
  rw [mem_singleSubst]
  constructor
  · rintro ⟨u, hu, hzu⟩; have hu' : u = w := hu; exact hu' ▸ hzu
  · intro hz; exact ⟨w, rfl, hz⟩

/-- `singleSubst a K (L₁ + L₂) = singleSubst a K L₁ + singleSubst a K L₂`. -/
theorem singleSubst_add [DecidableEq α] (a : α) (K L₁ L₂ : Language α) :
    singleSubst a K (L₁ + L₂) = singleSubst a K L₁ + singleSubst a K L₂ := by
  ext z
  simp only [mem_singleSubst, Language.mem_add]
  constructor
  · rintro ⟨w, hw | hw, hzw⟩
    · exact Or.inl ⟨w, hw, hzw⟩
    · exact Or.inr ⟨w, hw, hzw⟩
  · rintro (⟨w, hw, hzw⟩ | ⟨w, hw, hzw⟩)
    · exact ⟨w, Or.inl hw, hzw⟩
    · exact ⟨w, Or.inr hw, hzw⟩

/-- `singleSubst a K (L₁ * L₂) = singleSubst a K L₁ * singleSubst a K L₂`. -/
theorem singleSubst_mul [DecidableEq α] (a : α) (K L₁ L₂ : Language α) :
    singleSubst a K (L₁ * L₂) = singleSubst a K L₁ * singleSubst a K L₂ := by
  ext z
  rw [mem_singleSubst, Language.mem_mul]
  constructor
  · rintro ⟨w, hw, hzw⟩
    rcases Language.mem_mul.mp hw with ⟨u, hu, v, hv, rfl⟩
    rw [substWord_append, Language.mem_mul] at hzw
    rcases hzw with ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, mem_singleSubst.mpr ⟨u, hu, hx⟩, y, mem_singleSubst.mpr ⟨v, hv, hy⟩, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    rcases mem_singleSubst.mp hx with ⟨u, hu, hxu⟩
    rcases mem_singleSubst.mp hy with ⟨v, hv, hyv⟩
    exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, by rw [substWord_append]; exact ⟨x, hxu, y, hyv, rfl⟩⟩

/-- Monotonicity of `singleSubst` in both `K` and `L`. -/
theorem singleSubst_mono [DecidableEq α] {a : α} {K₁ K₂ L₁ L₂ : Language α}
    (hK : K₁ ≤ K₂) (hL : L₁ ≤ L₂) :
    singleSubst a K₁ L₁ ≤ singleSubst a K₂ L₂ := by
  have hword : ∀ w : List α,
      substWord (fun c ↦ if c = a then K₁ else {[c]}) w ≤
        substWord (fun c ↦ if c = a then K₂ else {[c]}) w := by
    intro w
    induction w with
    | nil => rw [substWord_nil, substWord_nil]
    | cons c ws ih =>
      rw [substWord_cons, substWord_cons]
      intro z hz
      rcases Language.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
      refine ⟨x, ?_, y, ih hy, rfl⟩
      by_cases hca : c = a
      · simp only [hca, ↓reduceIte] at hx ⊢; exact hK hx
      · simp only [hca, ↓reduceIte] at hx ⊢; exact hx
  intro z hz
  rcases mem_singleSubst.mp hz with ⟨w, hw, hzw⟩
  exact mem_singleSubst.mpr ⟨w, hL hw, hword w hzw⟩

/-- The quotient complexity of `⊤ : Language α` is `1`. -/
theorem quotientComplexity_top : quotientComplexity (⊤ : Language α) = 1 := by
  rw [quotientComplexity_eq_ncard]
  have hQ : quotientSet (⊤ : Language α) = {⊤} := by
    ext R
    simp only [mem_quotientSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩
      ext y; rw [Language.mem_leftQuotient]; exact iff_of_true trivial trivial
    · rintro rfl; exact ⟨[], by simp⟩
  rw [hQ, Set.ncard_singleton]

/-- Singular substitution `L^{a ← K}` preserves downward closedness when both `L` and `K` are
downward closed. -/
theorem isDownwardClosed_singleSubst [DecidableEq α] {L K : Language α}
    (hL : IsDownwardClosed L) (hK : IsDownwardClosed K) (a : α) :
    IsDownwardClosed (singleSubst a K L) := by
  let ρ : α → Language α := fun c ↦ if c = a then K else {[c]}
  have hstep : ∀ (u : List α) {x y : List α}, x <+ y → y ∈ substWord ρ u →
      ∃ u', u' <+ u ∧ x ∈ substWord ρ u' := by
    intro u
    induction u with
    | nil =>
      intro x y hxy hy
      rw [substWord_nil, Language.mem_one] at hy
      subst hy
      exact ⟨[], .slnil, by rw [List.sublist_nil.mp hxy, substWord_nil, Language.mem_one]⟩
    | cons c u ih =>
      intro x y hxy hy
      rw [substWord_cons, Language.mem_mul] at hy
      rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      rcases List.sublist_append_iff.mp hxy with ⟨x₁, x₂, rfl, hx₁, hx₂⟩
      rcases ih hx₂ hy₂ with ⟨u', hu'u, hx₂'⟩
      by_cases hca : c = a
      · refine ⟨c :: u', hu'u.cons_cons c, ?_⟩
        rw [substWord_cons, Language.mem_mul]
        have hy₁K : y₁ ∈ K := by simpa [ρ, hca] using hy₁
        exact ⟨x₁, by simpa [ρ, hca] using isDownwardClosed_iff.mp hK hx₁ hy₁K, x₂, hx₂', rfl⟩
      · simp only [ρ, hca, ↓reduceIte] at hy₁
        have hy₁' : y₁ = [c] := hy₁
        subst hy₁'
        cases hx₁ with
        | cons _ hnil =>
          rw [List.sublist_nil.mp hnil, List.nil_append]
          exact ⟨u', hu'u.cons c, hx₂'⟩
        | cons_cons _ hnil =>
          rw [List.sublist_nil.mp hnil]
          refine ⟨c :: u', hu'u.cons_cons c, ?_⟩
          rw [substWord_cons, Language.mem_mul]
          exact ⟨[c], by simp [ρ, hca], x₂, hx₂', rfl⟩
  rw [isDownwardClosed_iff]
  intro x y hxy hy
  rcases mem_singleSubst.mp hy with ⟨u, hu, hyu⟩
  rcases hstep u hxy hyu with ⟨u', hu'u, hxu'⟩
  exact mem_singleSubst.mpr ⟨u', isDownwardClosed_iff.mp hL hu'u hu, hxu'⟩

/-- Adding `1 = {ε}` to `K` does not change `singleSubst a K L` when `L` is downward closed. -/
theorem singleSubst_add_one_eq [DecidableEq α] {L : Language α} (hL : IsDownwardClosed L)
    (a : α) (K : Language α) :
    singleSubst a (K + 1) L = singleSubst a K L := by
  apply le_antisymm
  · let ρ₁ : α → Language α := fun c ↦ if c = a then K + 1 else {[c]}
    let ρ₀ : α → Language α := fun c ↦ if c = a then K else {[c]}
    have hred : ∀ (u : List α) {z : List α}, z ∈ substWord ρ₁ u →
        ∃ u', u' <+ u ∧ z ∈ substWord ρ₀ u' := by
      intro u
      induction u with
      | nil =>
        intro z hz
        rw [substWord_nil] at hz
        exact ⟨[], .slnil, by rw [substWord_nil]; exact hz⟩
      | cons c u ih =>
        intro z hz
        rw [substWord_cons, Language.mem_mul] at hz
        rcases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
        rcases ih hz₂ with ⟨u', hu'u, hz₂'⟩
        by_cases hca : c = a
        · simp only [ρ₁, hca, ↓reduceIte, Language.mem_add] at hz₁
          rcases hz₁ with hz₁K | hz₁1
          · refine ⟨c :: u', hu'u.cons_cons c, ?_⟩
            rw [substWord_cons, Language.mem_mul]
            exact ⟨z₁, by simpa [ρ₀, hca] using hz₁K, z₂, hz₂', rfl⟩
          · rw [Language.mem_one] at hz₁1
            subst hz₁1
            exact ⟨u', hu'u.cons c, by simpa using hz₂'⟩
        · refine ⟨c :: u', hu'u.cons_cons c, ?_⟩
          rw [substWord_cons, Language.mem_mul]
          exact ⟨z₁, by simpa [ρ₁, ρ₀, hca] using hz₁, z₂, hz₂', rfl⟩
    intro z hz
    rcases mem_singleSubst.mp hz with ⟨u, hu, hzu⟩
    rcases hred u hzu with ⟨u', hu'u, hzu'⟩
    exact mem_singleSubst.mpr ⟨u', isDownwardClosed_iff.mp hL hu'u hu, hzu'⟩
  · exact singleSubst_mono (fun _ hw ↦ Or.inl hw) le_rfl

/-- If `a ∉ langAlphabet L`, then `singleSubst a K L = L`. -/
theorem singleSubst_eq_self_of_not_mem_langAlphabet [DecidableEq α] {L : Language α} {a : α}
    (ha : a ∉ langAlphabet L) (K : Language α) :
    singleSubst a K L = L := by
  have hword : ∀ w : List α, a ∉ w →
      substWord (fun c ↦ if c = a then K else {[c]}) w = {w} := by
    intro w haw
    induction w with
    | nil => ext z; simp [Language.mem_one]
    | cons c ws ih =>
      have hca : c ≠ a := fun h ↦ haw (h ▸ List.mem_cons_self)
      have haws : a ∉ ws := fun h ↦ haw (List.mem_cons_of_mem c h)
      rw [substWord_cons, ih haws]
      simp only [hca, ↓reduceIte]
      ext z
      rw [Language.mem_mul]
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        have hx' : x = [c] := hx; have hy' : y = ws := hy
        subst hx' hy'; rfl
      · intro hz; have hz' : z = c :: ws := hz; exact ⟨[c], rfl, ws, rfl, hz'.symm⟩
  ext z
  rw [mem_singleSubst]
  constructor
  · rintro ⟨w, hw, hzw⟩
    have haw : a ∉ w := fun h ↦ ha (mem_langAlphabet.mpr ⟨w, hw, h⟩)
    rw [hword w haw] at hzw
    have hzw' : z = w := hzw
    exact hzw' ▸ hw
  · intro hz
    have haz : a ∉ z := fun h ↦ ha (mem_langAlphabet.mpr ⟨z, hz, h⟩)
    refine ⟨z, hz, ?_⟩
    rw [hword z haz]; rfl

/-- If `L` is downward closed, every quotient `L / x` is downward closed. -/
theorem isDownwardClosed_leftQuotient {L : Language α} (hL : IsDownwardClosed L)
    (x : List α) : IsDownwardClosed (L.leftQuotient x) := by
  rw [isDownwardClosed_iff]
  intro u v huv hv
  rw [Language.mem_leftQuotient] at hv ⊢
  exact isDownwardClosed_iff.mp hL ((List.Sublist.refl x).append huv) hv

/-- For downward-closed `L`, any quotient `Q ∈ quotientSet L` satisfies `Q ≤ L`. -/
theorem le_of_mem_quotientSet_of_isDownwardClosed {L Q : Language α}
    (hL : IsDownwardClosed L) (hQ : Q ∈ quotientSet L) : Q ≤ L := by
  rcases mem_quotientSet.mp hQ with ⟨x, rfl⟩
  intro y hy
  have hy' : y ∈ L.leftQuotient x := hy
  rw [Language.mem_leftQuotient] at hy'
  exact isDownwardClosed_iff.mp hL (List.sublist_append_right x y) hy'

/-- If `b ∉ langAlphabet L`, then `L.leftQuotient [b] = 0`. -/
theorem leftQuotient_char_eq_zero_of_not_mem_langAlphabet {L : Language α} {b : α}
    (hb : b ∉ langAlphabet L) : L.leftQuotient [b] = 0 := by
  ext y
  simp only [Language.mem_leftQuotient, Language.notMem_zero, iff_false]
  intro hby
  exact hb (mem_langAlphabet.mpr ⟨b :: y, hby, List.mem_cons_self⟩)

/-- For downward-closed `P, R`, if `P` is nonempty then `R ≤ P * R`. -/
private theorem le_mul_of_isDownwardClosed_nonempty {P R : Language α} (hP : IsDownwardClosed P)
    (hne : ∃ w, w ∈ P) : R ≤ P * R := by
  rcases hne with ⟨w, hw⟩
  have hnil : [] ∈ P := isDownwardClosed_iff.mp hP (List.nil_sublist w) hw
  intro y hy
  exact ⟨[], hnil, y, hy, rfl⟩

/-- Key counting lemma: if every nonempty element of `quotientSet M` is of the form `P * f Q`
with `P ∈ quotientSet K ∪ {1}`, `Q ∈ quotientSet L`, and both `0 ∈ quotientSet L` and
`0 ∈ quotientSet K`, then `κ(M) ≤ κ(K) * (κ(L) - 1) + 1 ≤ κ(L) * κ(K)`. -/
private theorem quotientComplexity_le_of_psi_cover {M L K : Language α}
    (hLfin : (quotientSet L).Finite) (hKfin : (quotientSet K).Finite)
    (hL0 : (0 : Language α) ∈ quotientSet L) (hK0 : (0 : Language α) ∈ quotientSet K)
    (f : Language α → Language α) (hf0 : f 0 = 0)
    (hcover : ∀ R ∈ quotientSet M,
      ∃ P ∈ insert (1 : Language α) (quotientSet K), ∃ Q ∈ quotientSet L, R = P * f Q) :
    quotientComplexity M ≤ quotientComplexity K * (quotientComplexity L - 1) + 1 ∧
      quotientComplexity K * (quotientComplexity L - 1) + 1 ≤
        quotientComplexity L * quotientComplexity K := by
  let PK : Set (Language α) := insert (1 : Language α) (quotientSet K \ {0})
  let QL : Set (Language α) := quotientSet L \ {0}
  let g : Language α × Language α → Language α := fun p ↦ p.1 * f p.2
  have hsub : quotientSet M ⊆ insert (0 : Language α) (g '' (PK ×ˢ QL)) := by
    intro R hR
    by_cases hR0 : R = 0
    · exact Or.inl hR0
    · right
      rcases hcover R hR with ⟨P, hP, Q, hQ, rfl⟩
      have hP0 : P ≠ 0 := fun h ↦ hR0 (by simp [h])
      have hQ0 : Q ≠ 0 := fun h ↦ hR0 (by simp [h, hf0])
      refine ⟨(P, Q), ⟨?_, ⟨hQ, hQ0⟩⟩, rfl⟩
      rcases hP with rfl | hPK
      · exact Or.inl rfl
      · exact Or.inr ⟨hPK, hP0⟩
  have hPK_fin : PK.Finite := hKfin.sdiff.insert 1
  have hQL_fin : QL.Finite := hLfin.sdiff
  have hPK_card : PK.ncard ≤ quotientComplexity K := by
    have hdiff : (quotientSet K \ {0}).ncard + 1 = (quotientSet K).ncard :=
      Set.ncard_sdiff_singleton_add_one hK0 hKfin
    rw [quotientComplexity_eq_ncard]
    calc
      PK.ncard ≤ (quotientSet K \ {0}).ncard + 1 := Set.ncard_insert_le _ _
      _ = (quotientSet K).ncard := hdiff
  have hQL_card : QL.ncard = quotientComplexity L - 1 := by
    have hdiff : (quotientSet L \ {0}).ncard + 1 = (quotientSet L).ncard :=
      Set.ncard_sdiff_singleton_add_one hL0 hLfin
    rw [quotientComplexity_eq_ncard]
    dsimp only [QL]
    omega
  have hM_le : quotientComplexity M ≤ quotientComplexity K * (quotientComplexity L - 1) + 1 := by
    rw [quotientComplexity_eq_ncard]
    calc
      (quotientSet M).ncard ≤ (insert (0 : Language α) (g '' (PK ×ˢ QL))).ncard :=
        Set.ncard_le_ncard hsub ((hPK_fin.prod hQL_fin).image g |>.insert 0)
      _ ≤ (g '' (PK ×ˢ QL)).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ (PK ×ˢ QL).ncard + 1 := Nat.add_le_add_right (Set.ncard_image_le (hPK_fin.prod hQL_fin)) 1
      _ = PK.ncard * QL.ncard + 1 := by rw [Set.ncard_prod]
      _ ≤ quotientComplexity K * (quotientComplexity L - 1) + 1 := by
        rw [hQL_card]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hPK_card) 1
  have hKpos : 1 ≤ quotientComplexity K := by
    have hdiff := Set.ncard_sdiff_singleton_add_one hK0 hKfin
    rw [quotientComplexity_eq_ncard]; omega
  have hLpos : 1 ≤ quotientComplexity L := by
    have hdiff := Set.ncard_sdiff_singleton_add_one hL0 hLfin
    rw [quotientComplexity_eq_ncard]; omega
  refine ⟨hM_le, ?_⟩
  have hmul : quotientComplexity K * (quotientComplexity L - 1) + quotientComplexity K =
      quotientComplexity L * quotientComplexity K := by
    rw [Nat.mul_sub_left_distrib, mul_one,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hLpos), mul_comm]
  omega

/-! ### Disjoint-alphabet quadratic bound (`main.tex:851-947`) -/

/-- Proposition `Psi_well_defined` (`main.tex:851-868`): if `L` and `K` are downward closed
with disjoint alphabets, then every left quotient `R ∈ quotientSet (L^{a ← K})` can be written
as `P * Q^{a ← K}` with `P ∈ quotientSet K ∪ {1}` and `Q ∈ quotientSet L`. -/
theorem exists_psi_pair_of_disjoint [DecidableEq α] {L K : Language α}
    (hL : IsDownwardClosed L) (hK : IsDownwardClosed K)
    (hdisj : Disjoint (langAlphabet L) (langAlphabet K)) (a : α) :
    ∀ R ∈ quotientSet (singleSubst a K L),
      ∃ P ∈ insert (1 : Language α) (quotientSet K), ∃ Q ∈ quotientSet L,
        R = P * singleSubst a K Q := by
  rintro _ hR
  rcases mem_quotientSet.mp hR with ⟨x, rfl⟩
  clear hR
  induction x using List.reverseRecOn with
  | nil =>
    exact ⟨1, Or.inl rfl, L, self_mem_quotientSet L, by simp⟩
  | append_singleton x' b ih =>
    have hstep : (singleSubst a K L).leftQuotient (x' ++ [b]) =
        ((singleSubst a K L).leftQuotient x').leftQuotient [b] := by
      ext y; simp [Language.mem_leftQuotient, List.append_assoc]
    rw [hstep]
    rcases ih with ⟨P', hP', Q', hQ', hEq⟩
    rw [hEq]
    have hP'_dc : IsDownwardClosed P' := by
      rcases hP' with rfl | hPK
      · rw [isDownwardClosed_iff]
        intro u v huv hv
        rw [Language.mem_one] at hv ⊢
        exact List.sublist_nil.mp (hv ▸ huv)
      · rcases mem_quotientSet.mp hPK with ⟨z, rfl⟩
        exact isDownwardClosed_leftQuotient hK z
    have hQ'_dc : IsDownwardClosed Q' := by
      rcases mem_quotientSet.mp hQ' with ⟨z, rfl⟩
      exact isDownwardClosed_leftQuotient hL z
    by_cases hP'0 : P' = 0
    · refine ⟨P', hP', Q', hQ', ?_⟩
      rw [hP'0, zero_mul]
      ext y; simp [Language.mem_leftQuotient]
    · have hP'ne : ∃ w, w ∈ P' := by
        by_contra hE; push Not at hE; apply hP'0; ext w; simp [hE w]
      rw [leftQuotient_mul_char_of_isDownwardClosed hP'_dc hP'ne]
      by_cases hP'b : P'.leftQuotient [b] = 0
      · rw [hP'b, zero_mul, zero_add, leftQuotient_singleSubst_char hQ'_dc a b]
        have hQ'a : Q'.leftQuotient [a] ∈ quotientSet L := by
          rcases mem_quotientSet.mp hQ' with ⟨z, rfl⟩
          exact mem_quotientSet.mpr
            ⟨z ++ [a], by ext y; simp [Language.mem_leftQuotient, List.append_assoc]⟩
        have hQ'b : Q'.leftQuotient [b] ∈ quotientSet L := by
          rcases mem_quotientSet.mp hQ' with ⟨z, rfl⟩
          exact mem_quotientSet.mpr
            ⟨z ++ [b], by ext y; simp [Language.mem_leftQuotient, List.append_assoc]⟩
        split_ifs with hba
        · subst hba
          exact ⟨K.leftQuotient [b], Or.inr (mem_quotientSet.mpr ⟨[b], rfl⟩),
            Q'.leftQuotient [b], hQ'a, rfl⟩
        · by_cases hbK : b ∈ langAlphabet K
          · have hbL : b ∉ langAlphabet L := Set.disjoint_right.mp hdisj hbK
            have hQ'b0 : Q'.leftQuotient [b] = 0 := by
              apply leftQuotient_char_eq_zero_of_not_mem_langAlphabet
              intro h; exact hbL (by
                rcases mem_langAlphabet.mp h with ⟨w, hw, hbw⟩
                exact mem_langAlphabet.mpr
                  ⟨w, le_of_mem_quotientSet_of_isDownwardClosed hL hQ' hw, hbw⟩)
            rw [hQ'b0, singleSubst_zero, zero_add]
            exact ⟨K.leftQuotient [b], Or.inr (mem_quotientSet.mpr ⟨[b], rfl⟩),
              Q'.leftQuotient [a], hQ'a, rfl⟩
          · have hKb0 : K.leftQuotient [b] = 0 :=
              leftQuotient_char_eq_zero_of_not_mem_langAlphabet hbK
            rw [hKb0, zero_mul, add_zero]
            exact ⟨1, Or.inl rfl, Q'.leftQuotient [b], hQ'b, by simp⟩
      · have hP'bne : ∃ w, w ∈ P'.leftQuotient [b] := by
          by_contra hE; push Not at hE; apply hP'b; ext w; simp [hE w]
        have hP'b_mem : P'.leftQuotient [b] ∈ insert (1 : Language α) (quotientSet K) := by
          rcases hP' with rfl | hPK
          · exfalso
            apply hP'b
            ext y; simp [Language.mem_leftQuotient, Language.mem_one]
          · right
            rcases mem_quotientSet.mp hPK with ⟨z, rfl⟩
            exact mem_quotientSet.mpr
              ⟨z ++ [b], by ext y; simp [Language.mem_leftQuotient, List.append_assoc]⟩
        refine ⟨P'.leftQuotient [b], hP'b_mem, Q', hQ', ?_⟩
        apply le_antisymm
        · intro y hy
          rcases hy with hy | hy
          · exact hy
          · have hsub : (singleSubst a K Q').leftQuotient [b] ≤ singleSubst a K Q' :=
              le_of_mem_quotientSet_of_isDownwardClosed
                (isDownwardClosed_singleSubst hQ'_dc hK a) (mem_quotientSet.mpr ⟨[b], rfl⟩)
            exact le_mul_of_isDownwardClosed_nonempty
              (isDownwardClosed_leftQuotient hP'_dc [b]) hP'bne (hsub hy)
        · intro y hy; exact Or.inl hy

/-- Remark `remark_plus` (`main.tex:870-874`): over the same alphabet `Fin 3`, for
`L = ↓(ab) + ↓(ba)` and `K = ↓(bbc)`, we have `L^{a ← K} / b = ↓(bcb) + ↓(bbc)`, which
cannot be written as `P * Q^{a ← K}` for any `P ∈ quotientSet K ∪ {1}` and `Q ∈ quotientSet L`. -/
theorem remark_plus_counterexample :
    let a : Fin 3 := 0
    let b : Fin 3 := 1
    let c : Fin 3 := 2
    let L : Language (Fin 3) :=
      downClosure ({[a, b]} : Language (Fin 3)) + downClosure ({[b, a]} : Language (Fin 3))
    let K : Language (Fin 3) := downClosure ({[b, b, c]} : Language (Fin 3))
    (singleSubst a K L).leftQuotient [b] =
        downClosure ({[b, c, b]} : Language (Fin 3)) +
          downClosure ({[b, b, c]} : Language (Fin 3)) ∧
      ∀ P ∈ insert (1 : Language (Fin 3)) (quotientSet K), ∀ Q ∈ quotientSet L,
        (singleSubst a K L).leftQuotient [b] ≠ P * singleSubst a K Q := by
  intro a b c L K
  have hL_dc : IsDownwardClosed L := by
    rw [isDownwardClosed_iff]
    intro x y hxy hy
    rcases hy with hy | hy
    · exact Or.inl (isDownwardClosed_iff.mp (isDownwardClosed_downClosure _) hxy hy)
    · exact Or.inr (isDownwardClosed_iff.mp (isDownwardClosed_downClosure _) hxy hy)
  have hLb : L.leftQuotient [b] = downClosure ({[a]} : Language (Fin 3)) := by
    ext y
    simp only [L, leftQuotient_add, Language.mem_add, Language.mem_leftQuotient,
      mem_downClosure_singleton, List.singleton_append]
    constructor
    · rintro (h | h)
      · dsimp only [a, b] at h
        cases h with
        | cons _ h' =>
          cases h' with
          | cons _ h'' => cases h''
          | cons_cons _ h'' => rw [List.sublist_nil.mp h'']; exact List.nil_sublist _
      · dsimp only [a, b] at h
        cases h with
        | cons _ h' =>
          cases h' with
          | cons _ h'' => cases h''
        | cons_cons _ h' => exact h'
    · intro hy; right; exact hy.cons_cons b
  have hLa : L.leftQuotient [a] = downClosure ({[b]} : Language (Fin 3)) := by
    ext y
    simp only [L, leftQuotient_add, Language.mem_add, Language.mem_leftQuotient,
      mem_downClosure_singleton, List.singleton_append]
    constructor
    · rintro (h | h)
      · dsimp only [a, b] at h
        cases h with
        | cons _ h' =>
          cases h' with
          | cons _ h'' => cases h''
        | cons_cons _ h' => exact h'
      · dsimp only [a, b] at h
        cases h with
        | cons _ h' =>
          cases h' with
          | cons _ h'' => cases h''
          | cons_cons _ h'' => rw [List.sublist_nil.mp h'']; exact List.nil_sublist _
    · intro hy; left; exact hy.cons_cons a
  have hKb : K.leftQuotient [b] = downClosure ({[b, c]} : Language (Fin 3)) := by
    ext y
    simp only [K, Language.mem_leftQuotient, mem_downClosure_singleton, List.singleton_append]
    constructor
    · intro h
      dsimp only [b, c] at h
      cases h with
      | cons _ h' =>
        cases h' with
        | cons _ h'' =>
          cases h'' with
          | cons _ h''' => cases h'''
        | cons_cons _ h'' => exact h''.cons b
      | cons_cons _ h' => exact h'
    · intro h; exact h.cons_cons b
  have hρa : singleSubst a K (downClosure ({[a]} : Language (Fin 3))) = K := by
    ext z
    rw [mem_singleSubst]
    constructor
    · rintro ⟨w, hw, hzw⟩
      rw [mem_downClosure_singleton] at hw
      cases hw with
      | cons _ hnil =>
        rw [List.sublist_nil.mp hnil, substWord_nil, Language.mem_one] at hzw
        rw [hzw]; exact mem_downClosure_singleton.mpr (List.nil_sublist _)
      | cons_cons _ hnil =>
        rw [List.sublist_nil.mp hnil, substWord_singleton] at hzw
        simpa using hzw
    · intro hz
      exact ⟨[a], mem_downClosure_singleton.mpr (List.Sublist.refl _), by
        rw [substWord_singleton]; simpa using hz⟩
  have hρb : singleSubst a K (downClosure ({[b]} : Language (Fin 3))) =
      downClosure ({[b]} : Language (Fin 3)) := by
    refine singleSubst_eq_self_of_not_mem_langAlphabet ?_ K
    intro h
    rcases mem_langAlphabet.mp h with ⟨w, hw, haw⟩
    have := (mem_downClosure_singleton.mp hw).subset haw
    simp [a, b] at this
  have hReq : (singleSubst a K L).leftQuotient [b] =
      downClosure ({[b, c, b]} : Language (Fin 3)) +
        downClosure ({[b, b, c]} : Language (Fin 3)) := by
    rw [leftQuotient_singleSubst_char hL_dc a b]
    simp only [show b ≠ a by decide, ↓reduceIte, hLb, hLa, hKb, hρa, hρb]
    have h3 : downClosure ({[b, c]} : Language (Fin 3)) * downClosure ({[b]} : Language (Fin 3)) =
        downClosure ({[b, c, b]} : Language (Fin 3)) := by
      rw [← downClosure_mul]
      congr 1; ext w; simp [Language.mem_mul, eq_comm]
    rw [h3, add_comm]
  refine ⟨hReq, ?_⟩
  intro P hP Q hQ hEq
  rw [hReq] at hEq
  -- Every word in `R` has length ≤ 3, and both `[b, c, b]` and `[b, b, c]` belong to `R`.
  have hlenR : ∀ w ∈ (downClosure ({[b, c, b]} : Language (Fin 3)) +
      downClosure ({[b, b, c]} : Language (Fin 3))), w.length ≤ 3 := by
    intro w hw
    rcases hw with hw | hw <;> exact (mem_downClosure_singleton.mp hw).length_le
  have hmem_bcb : [b, c, b] ∈ P * singleSubst a K Q :=
    hEq ▸ Or.inl (mem_downClosure_singleton.mpr (List.Sublist.refl _))
  have hmem_bbc : [b, b, c] ∈ P * singleSubst a K Q :=
    hEq ▸ Or.inr (mem_downClosure_singleton.mpr (List.Sublist.refl _))
  have hP_sub : P = 1 ∨ P = 0 ∨ P = downClosure ({[b, b, c]} : Language (Fin 3)) ∨
      P = downClosure ({[b, c]} : Language (Fin 3)) ∨
      P = downClosure ({[c]} : Language (Fin 3)) := by
    rcases hP with rfl | hPK
    · exact Or.inl rfl
    · rw [quotientSet_downClosure_singleton] at hPK
      rcases hPK with rfl | ⟨k, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · fin_cases k
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · left; ext y; simp [Language.mem_one]
  -- Classify `Q ∈ quotientSet L`: `Q ∈ {L, ↓(a), ↓(b), 1, 0}`.
  have hQ_sub : Q = L ∨ Q = downClosure ({[a]} : Language (Fin 3)) ∨
      Q = downClosure ({[b]} : Language (Fin 3)) ∨ Q = 1 ∨ Q = 0 := by
    rcases mem_quotientSet.mp hQ with ⟨x, rfl⟩
    cases x with
    | nil => left; simp
    | cons d xs =>
      cases xs with
      | nil =>
        fin_cases d
        · exact Or.inr (Or.inr (Or.inl hLa))
        · exact Or.inr (Or.inl hLb)
        · right; right; right; right
          ext y
          simp only [L, leftQuotient_add, Language.mem_add, Language.mem_leftQuotient,
            mem_downClosure_singleton, Language.notMem_zero, iff_false, not_or]
          constructor <;> (intro h; have := h.subset List.mem_cons_self; simp [a, b] at this)
      | cons d₂ xs' =>
        have hlen_ge : 2 ≤ (d :: d₂ :: xs').length := by simp
        by_cases hmem : d :: d₂ :: xs' ∈ L
        · right; right; right; left
          ext y
          rw [Language.mem_leftQuotient, Language.mem_one]
          constructor
          · intro hxy
            have hle : (d :: d₂ :: xs' ++ y).length ≤ 2 := by
              rcases hxy with h | h <;> exact (mem_downClosure_singleton.mp h).length_le
            simp only [List.length_append, List.length_cons] at hle
            exact List.eq_nil_of_length_eq_zero (by omega)
          · rintro rfl; simpa using hmem
        · right; right; right; right
          ext y
          simp only [Language.mem_leftQuotient, Language.notMem_zero, iff_false]
          intro hxy
          exact hmem (isDownwardClosed_iff.mp hL_dc (List.sublist_append_left _ _) hxy)
  -- Helper value for `singleSubst a K L`.
  have hρL : [b, b, c, b] ∈ singleSubst a K L := by
    refine mem_singleSubst.mpr
      ⟨[a, b], Or.inl (mem_downClosure_singleton.mpr (List.Sublist.refl _)), ?_⟩
    rw [substWord_cons, substWord_singleton, Language.mem_mul]
    exact ⟨[b, b, c], by simp [K], [b], by simp [a, b], rfl⟩
  have hPne : P ≠ 0 := by
    intro h; rw [h, zero_mul] at hmem_bcb; exact hmem_bcb
  rcases hQ_sub with rfl | rfl | rfl | rfl | rfl
  · -- `Q = L`: `[b, b, c, b] ∈ singleSubst a K L`, so length 4 word in `P * ρ(L)`!
    have hnilP : [] ∈ P := by
      rcases hP_sub with rfl | h0 | rfl | rfl | rfl
      · exact rfl
      · exact absurd h0 hPne
      · exact mem_downClosure_singleton.mpr (List.nil_sublist _)
      · exact mem_downClosure_singleton.mpr (List.nil_sublist _)
      · exact mem_downClosure_singleton.mpr (List.nil_sublist _)
    have h4 : [b, b, c, b] ∈ P * singleSubst a K L := ⟨[], hnilP, [b, b, c, b], hρL, rfl⟩
    have := hlenR [b, b, c, b] (hEq ▸ h4)
    simp at this
  · -- `Q = ↓(a)`: `ρ(Q) = K = ↓(bbc)`.
    rw [hρa] at hEq hmem_bcb
    rcases hP_sub with rfl | h0 | rfl | rfl | rfl
    · rw [one_mul] at hmem_bcb
      have hsub : [b, c, b] <+ [b, b, c] := mem_downClosure_singleton.mp hmem_bcb
      exact absurd hsub (by decide)
    · exact absurd h0 hPne
    · have h4 : [b, b, c, b, b, c] ∈ K * K :=
        ⟨[b, b, c], mem_downClosure_singleton.mpr (List.Sublist.refl _),
         [b, b, c], mem_downClosure_singleton.mpr (List.Sublist.refl _), rfl⟩
      have := hlenR [b, b, c, b, b, c] (hEq ▸ h4)
      simp at this
    · have h4 : [c, b, b, c] ∈ downClosure ({[b, c]} : Language (Fin 3)) * K :=
        ⟨[c], mem_downClosure_singleton.mpr (by decide),
         [b, b, c], mem_downClosure_singleton.mpr (List.Sublist.refl _), rfl⟩
      have := hlenR [c, b, b, c] (hEq ▸ h4)
      simp at this
    · have h4 : [c, b, b, c] ∈ downClosure ({[c]} : Language (Fin 3)) * K :=
        ⟨[c], mem_downClosure_singleton.mpr (List.Sublist.refl _),
         [b, b, c], mem_downClosure_singleton.mpr (List.Sublist.refl _), rfl⟩
      have := hlenR [c, b, b, c] (hEq ▸ h4)
      simp at this
  · -- `Q = ↓(b)`: `ρ(Q) = ↓(b)`.
    rw [hρb] at hEq hmem_bbc
    rcases hP_sub with rfl | h0 | rfl | rfl | rfl
    · rw [one_mul] at hmem_bbc
      have := (mem_downClosure_singleton.mp hmem_bbc).length_le
      simp at this
    · exact absurd h0 hPne
    · have h4 : [b, b, c, b] ∈ K * downClosure ({[b]} : Language (Fin 3)) :=
        ⟨[b, b, c], mem_downClosure_singleton.mpr (List.Sublist.refl _),
         [b], mem_downClosure_singleton.mpr (List.Sublist.refl _), rfl⟩
      have := hlenR [b, b, c, b] (hEq ▸ h4)
      simp at this
    · rcases Language.mem_mul.mp hmem_bbc with ⟨u, hu, v, hv, huv⟩
      have hsub : [b, b, c] <+ [b, c, b] := by
        rw [← huv]
        exact (mem_downClosure_singleton.mp hu).append (mem_downClosure_singleton.mp hv)
      exact absurd hsub (by decide)
    · rcases Language.mem_mul.mp hmem_bbc with ⟨u, hu, v, hv, huv⟩
      have hle : ([b, b, c] : List (Fin 3)).length ≤ 2 := by
        rw [← huv, List.length_append]
        have h1 := (mem_downClosure_singleton.mp hu).length_le
        have h2 := (mem_downClosure_singleton.mp hv).length_le
        simp at h1 h2; omega
      simp at hle
  · -- `Q = 1`: `ρ(1) = 1`, so `P * 1 = P ≤ ↓(bbc)` cannot contain `[b, c, b]`.
    rw [singleSubst_one, mul_one] at hmem_bcb
    rcases hP_sub with rfl | h0 | rfl | rfl | rfl
    · cases hmem_bcb
    · exact absurd h0 hPne
    · exact absurd (mem_downClosure_singleton.mp hmem_bcb) (by decide)
    · exact absurd (mem_downClosure_singleton.mp hmem_bcb).length_le (by simp)
    · exact absurd (mem_downClosure_singleton.mp hmem_bcb).length_le (by simp)
  · -- `Q = 0`: `P * 0 = 0`, cannot contain `[b, c, b]`.
    rw [singleSubst_zero, mul_zero] at hmem_bcb
    exact hmem_bcb

/-- Remark `remark_non_empty` (`main.tex:876-880`): if `R = P * singleSubst a K Q` is nonempty,
then both `P ≠ 0` and `Q ≠ 0`. -/
theorem psi_pair_ne_zero_of_ne_zero [DecidableEq α] {a : α} {K P Q : Language α}
    (hne : ∃ w, w ∈ P * singleSubst a K Q) : P ≠ 0 ∧ Q ≠ 0 := by
  rcases hne with ⟨w, hw⟩
  refine ⟨fun h ↦ by rw [h, zero_mul] at hw; exact hw,
    fun h ↦ by rw [h, singleSubst_zero, mul_zero] at hw; exact hw⟩

/-- Sharp Theorem `upperbound_replace_diff` (`main.tex:883-913`): for downward-closed `L, K`
with disjoint alphabets and finite quotient sets, if `K ≠ 0` (or `L ≠ ⊤`), then
`κ(L^{a ← K}) ≤ κ(L) * κ(K)`. -/
theorem quotientComplexity_singleSubst_le_of_disjoint [DecidableEq α] {L K : Language α}
    (hL : IsDownwardClosed L) (hK : IsDownwardClosed K)
    (hLfin : (quotientSet L).Finite) (hKfin : (quotientSet K).Finite)
    (hdisj : Disjoint (langAlphabet L) (langAlphabet K)) (a : α)
    (hKne : (∃ w, w ∈ K) ∨ L ≠ ⊤) :
    quotientComplexity (singleSubst a K L) ≤ quotientComplexity L * quotientComplexity K := by
  by_cases hLtop : L = ⊤
  · subst hLtop
    have hKne' : ∃ w, w ∈ K := hKne.resolve_right (not_not.mpr rfl)
    have hKalph : langAlphabet K = ∅ := by
      ext c
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hc
      exact Set.disjoint_right.mp hdisj hc (mem_langAlphabet.mpr ⟨[c], trivial, List.mem_cons_self⟩)
    have hKeq1 : K = 1 := by
      ext w
      rw [Language.mem_one]
      constructor
      · intro hw
        cases w with
        | nil => rfl
        | cons c ws =>
          have : c ∈ langAlphabet K := mem_langAlphabet.mpr ⟨c :: ws, hw, List.mem_cons_self⟩
          rw [hKalph] at this; exact this.elim
      · rintro rfl
        rcases hKne' with ⟨u, hu⟩
        exact isDownwardClosed_iff.mp hK (List.nil_sublist u) hu
    subst hKeq1
    have hsubst_eq : singleSubst a 1 (⊤ : Language α) = avoidLang a := by
      ext z
      rw [mem_singleSubst, mem_avoidLang]
      constructor
      · rintro ⟨w, -, hzw⟩
        have hnoa : ∀ u : List α,
            ∀ y ∈ substWord (fun c ↦ if c = a then (1 : Language α) else {[c]}) u,
            a ∉ y := by
          intro u
          induction u with
          | nil => intro y hy; rw [substWord_nil, Language.mem_one] at hy; simp [hy]
          | cons c ws ih =>
            intro y hy
            rw [substWord_cons, Language.mem_mul] at hy
            rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
            by_cases hca : c = a
            · simp only [hca, ↓reduceIte, Language.mem_one] at hy₁
              subst hy₁; simpa using ih y₂ hy₂
            · simp only [hca, ↓reduceIte] at hy₁
              have hy₁' : y₁ = [c] := hy₁
              subst hy₁'
              simp [Ne.symm hca, ih y₂ hy₂]
        exact hnoa w z hzw
      · intro haz
        refine ⟨z, trivial, ?_⟩
        induction z with
        | nil => rw [substWord_nil, Language.mem_one]
        | cons c zs ih =>
          have hca : c ≠ a := fun h ↦ haz (h ▸ List.mem_cons_self)
          have hazs : a ∉ zs := fun h ↦ haz (List.mem_cons_of_mem c h)
          rw [substWord_cons, Language.mem_mul]
          exact ⟨[c], by simp [hca], zs, ih hazs, rfl⟩
    rw [hsubst_eq]
    have havoid_card : quotientComplexity (avoidLang a) = 2 := by
      have h := quotientComplexity_boundedCountLang a 0
      have heq : avoidLang a = boundedCountLang a 0 := by
        ext w; simp [List.count_eq_zero]
      rwa [heq]
    have hone2 : quotientComplexity (1 : Language α) = 2 := by
      rw [quotientComplexity_eq_ncard]
      have hQ : quotientSet (1 : Language α) = {1, 0} := by
        ext R
        simp only [mem_quotientSet, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, rfl⟩
          cases x with
          | nil => left; simp
          | cons c xs => right; ext y; simp [Language.mem_leftQuotient, Language.mem_one]
        · rintro (rfl | rfl)
          · exact ⟨[], by simp⟩
          · exact ⟨[a], by ext y; simp [Language.mem_leftQuotient, Language.mem_one]⟩
      rw [hQ, Set.ncard_pair (fun h ↦ by
        have h0 : ([] : List α) ∈ (0 : Language α) := h ▸ (rfl : ([] : List α) ∈ (1 : Language α))
        exact h0)]
    rw [havoid_card, quotientComplexity_top, hone2]
  · by_cases hKtop : K = ⊤
    · subst hKtop
      have hLalph : langAlphabet L = ∅ := by
        ext c
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hc
        exact Set.disjoint_left.mp hdisj hc
          (mem_langAlphabet.mpr ⟨[c], trivial, List.mem_cons_self⟩)
      have haL : a ∉ langAlphabet L := by rw [hLalph]; simp
      rw [singleSubst_eq_self_of_not_mem_langAlphabet haL ⊤, quotientComplexity_top, mul_one]
    · have hL0 : (0 : Language α) ∈ quotientSet L :=
        (zero_mem_quotientSet_iff_of_isDownwardClosed hL).mpr hLtop
      have hK0 : (0 : Language α) ∈ quotientSet K :=
        (zero_mem_quotientSet_iff_of_isDownwardClosed hK).mpr hKtop
      have hbound := quotientComplexity_le_of_psi_cover hLfin hKfin hL0 hK0
        (singleSubst a K) (singleSubst_zero a K)
        (exists_psi_pair_of_disjoint hL hK hdisj a)
      exact hbound.1.trans hbound.2

/-- Counterexample to `upperbound_replace_diff` (`main.tex:883-887`),
Corollary (`main.tex:923-929`), and `thm_productstate` (`main.tex:975-980`) when `K = ∅`
and `L = Σ^*`: `κ(L) = 1`, `κ(K) = 1`, yet `κ(L^{a ← ∅}) = 2 > 1 * 1`. -/
theorem upperbound_replace_diff_empty_counterexample :
    let a : Fin 1 := 0
    let I : AtomProduct (Fin 1) := [.star Set.univ]
    let L : Language (Fin 1) := AtomProduct.eval I
    let K : Language (Fin 1) := 0
    IsDownwardClosed L ∧ IsDownwardClosed K ∧
      Disjoint (langAlphabet L) (langAlphabet K) ∧
      quotientComplexity L = 1 ∧ quotientComplexity K = 1 ∧
      quotientComplexity (singleSubst a K L) = 2 := by
  intro a I L K
  have hLtop : L = ⊤ := by
    ext w
    exact iff_of_true (by simp [L, I]) trivial
  have hsubst : singleSubst a K L = 1 := by
    rw [hLtop]
    ext z
    rw [mem_singleSubst, Language.mem_one]
    constructor
    · rintro ⟨w, -, hzw⟩
      cases w with
      | nil => simpa [Language.mem_one] using hzw
      | cons c ws =>
        have hca : c = a := Subsingleton.elim c a
        simp [hca, K] at hzw
    · rintro rfl
      exact ⟨[], trivial, by simp [Language.mem_one]⟩
  have hQ0 : quotientComplexity (0 : Language (Fin 1)) = 1 := by
    rw [quotientComplexity_eq_ncard]
    have hQ : quotientSet (0 : Language (Fin 1)) = {0} := by
      ext R; simp only [mem_quotientSet, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx]; ext y; simp [Language.mem_leftQuotient],
        fun h ↦ ⟨[], by simp [h]⟩⟩
    rw [hQ, Set.ncard_singleton]
  have hQ1 : quotientComplexity (1 : Language (Fin 1)) = 2 := by
    have h1 : (1 : Language (Fin 1)) = downClosure ({[]} : Language (Fin 1)) := by
      ext y; simp [Language.mem_one]
    rw [h1, quotientComplexity_downClosure_singleton]
    rfl
  have hKalph : langAlphabet K = ∅ := by
    ext c; simp [K, mem_langAlphabet]
  refine ⟨AtomProduct.isDownwardClosed_eval I,
    by rw [isDownwardClosed_iff]; intro _ _ _ h; exact h.elim,
    by rw [hKalph]; exact disjoint_bot_right,
    by rw [hLtop]; exact quotientComplexity_top, hQ0, by rw [hsubst]; exact hQ1⟩

/-- Corollary (`main.tex:923-937`): for downward-closed `L` and downward-closed `K_a`
with pairwise disjoint alphabets on a finite alphabet `α` (where `K_a ≠ 0` for `a ∈ Σ(L)`, or
`L ≠ ⊤`), `κ(subst K L) ≤ κ(L) * ∏ a ∈ Σ(L), κ(K a)`. -/
theorem quotientComplexity_subst_le_of_pairwiseDisjoint [Finite α]
    {L : Language α} {K : α → Language α}
    (hL : IsDownwardClosed L) (hK : ∀ a ∈ langAlphabet L, IsDownwardClosed (K a))
    (hKne : (∀ a ∈ langAlphabet L, ∃ w, w ∈ K a) ∨ L ≠ ⊤)
    (hdisjL : ∀ a ∈ langAlphabet L, Disjoint (langAlphabet L) (langAlphabet (K a)))
    (hdisjK : ∀ a ∈ langAlphabet L, ∀ b ∈ langAlphabet L, a ≠ b →
      Disjoint (langAlphabet (K a)) (langAlphabet (K b))) :
    quotientComplexity (subst K L) ≤
      quotientComplexity L *
        ∏ a ∈ (Set.toFinite (langAlphabet L)).toFinset, quotientComplexity (K a) := by
  classical
  let S₀ : Finset α := (Set.toFinite (langAlphabet L)).toFinset
  let substOn (S : Finset α) : Language α :=
    subst (fun c ↦ if c ∈ S then K c else {[c]}) L
  have hdc : ∀ S : Finset α, S ⊆ S₀ → IsDownwardClosed (substOn S) := by
    intro S hS
    have hstep : ∀ (u : List α) {x y : List α}, x <+ y →
        y ∈ substWord (fun c ↦ if c ∈ S then K c else {[c]}) u →
        ∃ u', u' <+ u ∧ x ∈ substWord (fun c ↦ if c ∈ S then K c else {[c]}) u' := by
      intro u
      induction u with
      | nil =>
        intro x y hxy hy
        rw [substWord_nil, Language.mem_one] at hy
        subst hy
        exact ⟨[], .slnil, by rw [List.sublist_nil.mp hxy, substWord_nil, Language.mem_one]⟩
      | cons c u ih =>
        intro x y hxy hy
        rw [substWord_cons, Language.mem_mul] at hy
        rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        rcases List.sublist_append_iff.mp hxy with ⟨x₁, x₂, rfl, hx₁, hx₂⟩
        rcases ih hx₂ hy₂ with ⟨u', hu'u, hx₂'⟩
        by_cases hcS : c ∈ S
        · have hcL : c ∈ langAlphabet L := (Set.toFinite (langAlphabet L)).mem_toFinset.mp (hS hcS)
          refine ⟨c :: u', hu'u.cons_cons c, ?_⟩
          rw [substWord_cons, Language.mem_mul]
          have hy₁K : y₁ ∈ K c := by simpa [hcS] using hy₁
          exact ⟨x₁, by simpa [hcS] using isDownwardClosed_iff.mp (hK c hcL) hx₁ hy₁K, x₂, hx₂',
            rfl⟩
        · simp only [hcS, ↓reduceIte] at hy₁
          have hy₁' : y₁ = [c] := hy₁
          subst hy₁'
          cases hx₁ with
          | cons _ hnil =>
            rw [List.sublist_nil.mp hnil, List.nil_append]
            exact ⟨u', hu'u.cons c, hx₂'⟩
          | cons_cons _ hnil =>
            rw [List.sublist_nil.mp hnil]
            refine ⟨c :: u', hu'u.cons_cons c, ?_⟩
            rw [substWord_cons, Language.mem_mul]
            exact ⟨[c], by simp [hcS], x₂, hx₂', rfl⟩
    rw [isDownwardClosed_iff]
    intro x y hxy hy
    rcases mem_subst.mp hy with ⟨u, hu, hyu⟩
    rcases hstep u hxy hyu with ⟨u', hu'u, hxu'⟩
    exact mem_subst.mpr ⟨u', isDownwardClosed_iff.mp hL hu'u hu, hxu'⟩
  have halph : ∀ S : Finset α,
      langAlphabet (substOn S) ⊆ langAlphabet L ∪ ⋃ c ∈ S, langAlphabet (K c) := by
    intro S b hb
    rcases mem_langAlphabet.mp hb with ⟨z, hz, hbz⟩
    rcases mem_subst.mp hz with ⟨w, hw, hzw⟩
    have hrec : ∀ u : List α, ∀ y ∈ substWord (fun c ↦ if c ∈ S then K c else {[c]}) u,
        b ∈ y → b ∈ u ∨ ∃ c ∈ S, b ∈ langAlphabet (K c) := by
      intro u
      induction u with
      | nil => intro y hy hby; rw [substWord_nil, Language.mem_one] at hy; simp [hy] at hby
      | cons c us ih =>
        intro y hy hby
        rw [substWord_cons, Language.mem_mul] at hy
        rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        rcases List.mem_append.mp hby with hb1 | hb2
        · by_cases hcS : c ∈ S
          · right
            refine ⟨c, hcS, mem_langAlphabet.mpr ⟨y₁, by simpa [hcS] using hy₁, hb1⟩⟩
          · simp only [hcS, ↓reduceIte] at hy₁
            have hy₁' : y₁ = [c] := hy₁
            subst hy₁'
            left; rw [List.mem_singleton.mp hb1]; exact List.mem_cons_self
        · rcases ih y₂ hy₂ hb2 with hbu | hK'
          · exact Or.inl (List.mem_cons_of_mem c hbu)
          · exact Or.inr hK'
    rcases hrec w z hzw hbz with hbw | ⟨c, hcS, hbc⟩
    · exact Or.inl (mem_langAlphabet.mpr ⟨w, hw, hbw⟩)
    · exact Or.inr (Set.mem_biUnion hcS hbc)
  have hne_top : ∀ S : Finset α, S ⊆ S₀ → L ≠ ⊤ → substOn S ≠ ⊤ := by
    intro S hS hLtop
    by_cases hSne : S = ∅
    · subst hSne
      intro htop
      apply hLtop
      ext z
      have hz : z ∈ substOn ∅ := htop ▸ trivial
      rcases mem_subst.mp hz with ⟨w, hw, hzw⟩
      have hword : ∀ u : List α, substWord (fun c ↦ if c ∈ (∅ : Finset α) then K c else {[c]}) u =
          {u} := by
        intro u; induction u with
        | nil => ext y; simp [Language.mem_one]
        | cons c us ih =>
          rw [substWord_cons, ih]; ext y; rw [Language.mem_mul]
          constructor
          · rintro ⟨x, hx, t, ht, rfl⟩
            have hx' : x = [c] := by simpa using hx
            have ht' : t = us := ht
            subst hx' ht'; rfl
          · intro hy; have hy' : y = c :: us := hy; exact ⟨[c], by simp, us, rfl, hy'.symm⟩
      rw [hword w] at hzw
      have hzw' : z = w := hzw
      exact iff_of_true (hzw' ▸ hw) trivial
    · obtain ⟨c, hcS⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
      have hcL : c ∈ langAlphabet L := (Set.toFinite (langAlphabet L)).mem_toFinset.mp (hS hcS)
      have hc_not : ∀ z ∈ substOn S, c ∉ z := by
        rintro z hz hcz
        rcases mem_subst.mp hz with ⟨w, -, hzw⟩
        have hrec : ∀ u : List α, ∀ y ∈ substWord (fun d ↦ if d ∈ S then K d else {[d]}) u,
            c ∈ y → ∃ d ∈ S, c ∈ langAlphabet (K d) := by
          intro u
          induction u with
          | nil => intro y hy hcy; rw [substWord_nil, Language.mem_one] at hy; simp [hy] at hcy
          | cons d us ih =>
            intro y hy hcy
            rw [substWord_cons, Language.mem_mul] at hy
            rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
            rcases List.mem_append.mp hcy with hc1 | hc2
            · by_cases hdS : d ∈ S
              · exact ⟨d, hdS, mem_langAlphabet.mpr ⟨y₁, by simpa [hdS] using hy₁, hc1⟩⟩
              · simp only [hdS, ↓reduceIte] at hy₁
                have hy₁' : y₁ = [d] := hy₁
                subst hy₁'
                rw [List.mem_singleton.mp hc1] at hcS
                exact absurd hcS hdS
            · exact ih y₂ hy₂ hc2
        rcases hrec w z hzw hcz with ⟨d, hdS, hcd⟩
        have hdL : d ∈ langAlphabet L := (Set.toFinite (langAlphabet L)).mem_toFinset.mp (hS hdS)
        exact Set.disjoint_left.mp (hdisjL d hdL) hcL hcd
      intro htop
      exact hc_not [c] (htop ▸ trivial) List.mem_cons_self
  -- For `a ∈ langAlphabet L` and `a ∉ S`, `substOn (insert a S) = singleSubst a (K a) (substOn S)`.
  have hinsert : ∀ (S : Finset α) (a : α), S ⊆ S₀ → a ∈ langAlphabet L → a ∉ S →
      substOn (insert a S) = singleSubst a (K a) (substOn S) := by
    intro S a hS haL haS
    have hword : ∀ w : List α,
        substWord (fun c ↦ if c ∈ insert a S then K c else {[c]}) w =
          singleSubst a (K a) (substWord (fun c ↦ if c ∈ S then K c else {[c]}) w) := by
      intro w
      induction w with
      | nil => rw [substWord_nil, substWord_nil, singleSubst_one]
      | cons c ws ih =>
        rw [substWord_cons, ih, substWord_cons, singleSubst_mul]
        congr 1
        by_cases hca : c = a
        · subst hca
          simp only [Finset.mem_insert_self, ↓reduceIte, haS, singleSubst_singleton,
            substWord_singleton]
        · have hmem : (c ∈ insert a S) ↔ c ∈ S := by simp [hca]
          simp only [hmem]
          by_cases hcS : c ∈ S
          · simp only [hcS, ↓reduceIte]
            have hcL : c ∈ langAlphabet L :=
              (Set.toFinite (langAlphabet L)).mem_toFinset.mp (hS hcS)
            have haKc : a ∉ langAlphabet (K c) := Set.disjoint_left.mp (hdisjL c hcL) haL
            exact (singleSubst_eq_self_of_not_mem_langAlphabet haKc (K a)).symm
          · simp only [hcS, ↓reduceIte, singleSubst_singleton, substWord_singleton, hca]
    ext z
    simp only [substOn, mem_singleSubst, mem_subst]
    constructor
    · rintro ⟨w, hw, hzw⟩
      rw [hword w, mem_singleSubst] at hzw
      rcases hzw with ⟨y, hy, hzy⟩
      exact ⟨y, ⟨w, hw, hy⟩, hzy⟩
    · rintro ⟨y, ⟨w, hw, hy⟩, hzy⟩
      refine ⟨w, hw, ?_⟩
      rw [hword w, mem_singleSubst]
      exact ⟨y, hy, hzy⟩
  -- Prove by induction on `S ⊆ S₀` where `S₀ = (Set.toFinite (langAlphabet L)).toFinset`!
  have hbound_S : ∀ S : Finset α, S ⊆ S₀ →
      quotientComplexity (substOn S) ≤
        quotientComplexity L * ∏ a ∈ S, quotientComplexity (K a) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have h0 : substOn ∅ = L := by
        have hword : ∀ w : List α, substWord (fun c ↦ {[c]}) w = {w} := by
          intro w; induction w with
          | nil => ext z; simp [Language.mem_one]
          | cons c ws ih =>
            rw [substWord_cons, ih]; ext z; rw [Language.mem_mul]
            constructor
            · rintro ⟨x, hx, y, hy, rfl⟩
              have hx' : x = [c] := hx; have hy' : y = ws := hy; subst hx' hy'; rfl
            · intro hz; have hz' : z = c :: ws := hz; exact ⟨[c], rfl, ws, rfl, hz'.symm⟩
        ext z; simp only [substOn, Finset.notMem_empty, ↓reduceIte, mem_subst, hword]
        exact ⟨fun ⟨w, hw, hzw⟩ ↦ by have hzw' : z = w := hzw; exact hzw' ▸ hw,
          fun hz ↦ ⟨z, hz, rfl⟩⟩
      rw [h0, Finset.prod_empty, mul_one]
    | @insert a S haS ih =>
      intro hsub
      have haL : a ∈ langAlphabet L :=
        (Set.toFinite (langAlphabet L)).mem_toFinset.mp (hsub (Finset.mem_insert_self a S))
      have hSsub : S ⊆ S₀ := (Finset.subset_insert a S).trans hsub
      rw [hinsert S a hSsub haL haS, Finset.prod_insert haS]
      have hdisj_step : Disjoint (langAlphabet (substOn S)) (langAlphabet (K a)) := by
        refine Set.disjoint_left.mpr fun b hb1 hb2 ↦ ?_
        rcases halph S hb1 with hbL | hbU
        · exact Set.disjoint_left.mp (hdisjL a haL) hbL hb2
        · rcases Set.mem_iUnion₂.mp hbU with ⟨c, hcS, hbc⟩
          have hcL : c ∈ langAlphabet L :=
            (Set.toFinite (langAlphabet L)).mem_toFinset.mp (hSsub hcS)
          have hca : c ≠ a := fun h ↦ haS (h ▸ hcS)
          exact Set.disjoint_left.mp (hdisjK c hcL a haL hca) hbc hb2
      have hKne_step : (∃ w, w ∈ K a) ∨ substOn S ≠ ⊤ := by
        rcases hKne with hne | hLtop
        · exact Or.inl (hne a haL)
        · exact Or.inr (hne_top S hSsub hLtop)
      have hstep := quotientComplexity_singleSubst_le_of_disjoint (hdc S hSsub) (hK a haL)
        (finite_quotientSet_of_isRegular (isRegular_of_isDownwardClosed (hdc S hSsub)))
        (finite_quotientSet_of_isRegular (isRegular_of_isDownwardClosed (hK a haL)))
        hdisj_step a hKne_step
      calc
        quotientComplexity (singleSubst a (K a) (substOn S))
            ≤ quotientComplexity (substOn S) * quotientComplexity (K a) := hstep
        _ ≤ (quotientComplexity L * ∏ c ∈ S, quotientComplexity (K c)) *
              quotientComplexity (K a) := Nat.mul_le_mul_right _ (ih hSsub)
        _ = quotientComplexity L * (quotientComplexity (K a) *
              ∏ c ∈ S, quotientComplexity (K c)) := by ring
  have hS₀_eq : subst K L = substOn S₀ := by
    ext z
    simp only [substOn, mem_subst]
    constructor <;> (rintro ⟨w, hw, hzw⟩; refine ⟨w, hw, ?_⟩)
    · have hweq : substWord K w = substWord (fun c ↦ if c ∈ S₀ then K c else {[c]}) w := by
        clear hzw
        induction w with
        | nil => rw [substWord_nil, substWord_nil]
        | cons c ws ih =>
          have hcS₀ : c ∈ S₀ :=
            (Set.toFinite (langAlphabet L)).mem_toFinset.mpr
              (mem_langAlphabet.mpr ⟨c :: ws, hw, List.mem_cons_self⟩)
          have hws : ws ∈ L := isDownwardClosed_iff.mp hL (List.sublist_cons_self c ws) hw
          rw [substWord_cons, substWord_cons, ih hws]
          simp only [hcS₀, ↓reduceIte]
      rwa [← hweq]
    · have hweq : substWord K w = substWord (fun c ↦ if c ∈ S₀ then K c else {[c]}) w := by
        clear hzw
        induction w with
        | nil => rw [substWord_nil, substWord_nil]
        | cons c ws ih =>
          have hcS₀ : c ∈ S₀ :=
            (Set.toFinite (langAlphabet L)).mem_toFinset.mpr
              (mem_langAlphabet.mpr ⟨c :: ws, hw, List.mem_cons_self⟩)
          have hws : ws ∈ L := isDownwardClosed_iff.mp hL (List.sublist_cons_self c ws) hw
          rw [substWord_cons, substWord_cons, ih hws]
          simp only [hcS₀, ↓reduceIte]
      rwa [hweq]
  rw [hS₀_eq]
  exact hbound_S S₀ le_rfl

/-- Open Conjecture `conjecture_finale` (`main.tex:944-946`), stated purely as a `Prop` with the
necessary `K ≠ 0` hypothesis: for downward-closed `L` and nonempty downward-closed `K` over a
finite alphabet, `κ(L^{a ← K}) ≤ κ(L) * κ(K)`. -/
def singularSubstConjecture : Prop :=
  ∀ (α : Type) [Finite α] [DecidableEq α] (a : α) (L K : Language α),
    IsDownwardClosed L → IsDownwardClosed K → (∃ w, w ∈ K) →
      quotientComplexity (singleSubst a K L) ≤ quotientComplexity L * quotientComplexity K

/-! ### Quadratic bound for products of atoms (`main.tex:950-998`) -/

/-- Key structural lemma for products: if `I / [a] < I / [b]`, then `(I / [b]) / [a] = I / [a]`. -/
theorem leftQuotient_atomProduct_char_of_lt (I : AtomProduct α) {a b : α}
    (hlt : (AtomProduct.eval I).leftQuotient [a] < (AtomProduct.eval I).leftQuotient [b]) :
    ((AtomProduct.eval I).leftQuotient [b]).leftQuotient [a] =
      (AtomProduct.eval I).leftQuotient [a] := by
  classical
  induction I with
  | nil =>
    have h0 : ∀ c : α, (AtomProduct.eval ([] : AtomProduct α)).leftQuotient [c] = 0 := fun c ↦ by
      ext y; simp [Language.mem_leftQuotient, Language.mem_one]
    rw [h0 a, h0 b] at hlt
    exact absurd hlt (lt_irrefl _)
  | cons e J ih =>
    have hchar : ∀ c : α, (AtomProduct.eval (e :: J)).leftQuotient [c] =
        match e with
        | .letter d => if d = c then AtomProduct.eval J else (AtomProduct.eval J).leftQuotient [c]
        | .star B => if c ∈ B then AtomProduct.eval (.star B :: J)
            else (AtomProduct.eval J).leftQuotient [c] := by
      intro c
      rw [AtomProduct.eval_cons,
        leftQuotient_mul_char_of_isDownwardClosed (Atom.isDownwardClosed_eval e)
          ⟨[], Atom.nil_mem_eval e⟩]
      cases e with
      | letter d =>
        dsimp only
        split_ifs with hdc
        · subst hdc
          rw [leftQuotient_atom_letter_eq_one, one_mul]
          apply le_antisymm
          · intro y hy; rcases hy with hy | hy
            · exact hy
            · have hy' : y ∈ (AtomProduct.eval J).leftQuotient [d] := hy
              rw [Language.mem_leftQuotient] at hy'
              exact isDownwardClosed_iff.mp (AtomProduct.isDownwardClosed_eval J)
                (List.sublist_cons_self d y) hy'
          · intro y hy; exact Or.inl hy
        · rw [leftQuotient_atom_letter_eq_zero hdc, zero_mul, zero_add]
      | star B =>
        dsimp only
        split_ifs with hcB
        · rw [leftQuotient_atom_star_eq_self hcB, AtomProduct.eval_cons]
          apply le_antisymm
          · intro y hy; rcases hy with hy | hy
            · exact hy
            · have hy' : y ∈ (AtomProduct.eval J).leftQuotient [c] := hy
              rw [Language.mem_leftQuotient] at hy'
              exact ⟨[], Atom.nil_mem_eval (.star B), y,
                isDownwardClosed_iff.mp (AtomProduct.isDownwardClosed_eval J)
                  (List.sublist_cons_self c y) hy', rfl⟩
          · intro y hy; exact Or.inl hy
        · rw [leftQuotient_atom_star_eq_zero hcB, zero_mul, zero_add]
    rw [hchar a, hchar b] at hlt ⊢
    cases e with
    | letter d =>
      dsimp only at hlt ⊢
      by_cases hda : d = a
      · have hle : (AtomProduct.eval J).leftQuotient [b] ≤ AtomProduct.eval J :=
          le_of_mem_quotientSet_of_isDownwardClosed (AtomProduct.isDownwardClosed_eval J)
            (mem_quotientSet.mpr ⟨[b], rfl⟩)
        split_ifs at hlt
        · exact absurd hlt (lt_irrefl _)
        · exact absurd hlt (not_lt_of_ge hle)
      · by_cases hdb : d = b
        · subst hdb; simp [hda]
        · simp only [hda, hdb, ↓reduceIte] at hlt ⊢
          exact ih hlt
    | star B =>
      dsimp only at hlt ⊢
      by_cases haB : a ∈ B
      · have hle : (AtomProduct.eval J).leftQuotient [b] ≤ AtomProduct.eval (.star B :: J) :=
          (le_of_mem_quotientSet_of_isDownwardClosed (AtomProduct.isDownwardClosed_eval J)
            (mem_quotientSet.mpr ⟨[b], rfl⟩)).trans
            (AtomProduct.eval_le_of_isSuffix (List.suffix_cons _ _))
        split_ifs at hlt
        · exact absurd hlt (lt_irrefl _)
        · exact absurd hlt (not_lt_of_ge hle)
      · by_cases hbB : b ∈ B
        · simp only [haB, hbB, ↓reduceIte]
          rw [hchar a]
          simp [haB]
        · simp only [haB, hbB, ↓reduceIte] at hlt ⊢
          exact ih hlt

/-- Lemma `psi for products` (`main.tex:950-973`): for any product of atoms `I` and downward-closed
`K` (with NO alphabet disjointness required!), every quotient of `I^{a ← K}` has the form
`P_K * P_I^{a ← K}` with `P_K ∈ quotientSet K ∪ {1}` and `P_I ∈ quotientSet I`. -/
theorem exists_psi_pair_of_atomProduct [DecidableEq α] (I : AtomProduct α) {K : Language α}
    (hK : IsDownwardClosed K) (a : α) :
    ∀ R ∈ quotientSet (singleSubst a K (AtomProduct.eval I)),
      ∃ P ∈ insert (1 : Language α) (quotientSet K),
        ∃ Q ∈ quotientSet (AtomProduct.eval I), R = P * singleSubst a K Q := by
  rintro _ hR
  rcases mem_quotientSet.mp hR with ⟨x, rfl⟩
  clear hR
  induction x using List.reverseRecOn with
  | nil =>
    exact ⟨1, Or.inl rfl, AtomProduct.eval I, self_mem_quotientSet _, by simp⟩
  | append_singleton x' b ih =>
    have hstep : (singleSubst a K (AtomProduct.eval I)).leftQuotient (x' ++ [b]) =
        ((singleSubst a K (AtomProduct.eval I)).leftQuotient x').leftQuotient [b] := by
      ext y; simp [Language.mem_leftQuotient, List.append_assoc]
    rw [hstep]
    rcases ih with ⟨P', hP', Q', hQ', hEq⟩
    rw [hEq]
    have hP'_dc : IsDownwardClosed P' := by
      rcases hP' with rfl | hPK
      · rw [isDownwardClosed_iff]
        intro u v huv hv; rw [Language.mem_one] at hv ⊢; exact List.sublist_nil.mp (hv ▸ huv)
      · rcases mem_quotientSet.mp hPK with ⟨z, rfl⟩
        exact isDownwardClosed_leftQuotient hK z
    have hQ'_dc : IsDownwardClosed Q' := by
      rcases mem_quotientSet.mp hQ' with ⟨z, rfl⟩
      exact isDownwardClosed_leftQuotient (AtomProduct.isDownwardClosed_eval I) z
    by_cases hP'0 : P' = 0
    · refine ⟨P', hP', Q', hQ', ?_⟩
      rw [hP'0, zero_mul]; ext y; simp [Language.mem_leftQuotient]
    · have hP'ne : ∃ w, w ∈ P' := by
        by_contra hE; push Not at hE; apply hP'0; ext w; simp [hE w]
      rw [leftQuotient_mul_char_of_isDownwardClosed hP'_dc hP'ne]
      by_cases hP'b : P'.leftQuotient [b] = 0
      · rw [hP'b, zero_mul, zero_add, leftQuotient_singleSubst_char hQ'_dc a b]
        have hQ'a : Q'.leftQuotient [a] ∈ quotientSet (AtomProduct.eval I) := by
          rcases mem_quotientSet.mp hQ' with ⟨z, rfl⟩
          exact mem_quotientSet.mpr
            ⟨z ++ [a], by ext y; simp [Language.mem_leftQuotient, List.append_assoc]⟩
        have hQ'b : Q'.leftQuotient [b] ∈ quotientSet (AtomProduct.eval I) := by
          rcases mem_quotientSet.mp hQ' with ⟨z, rfl⟩
          exact mem_quotientSet.mpr
            ⟨z ++ [b], by ext y; simp [Language.mem_leftQuotient, List.append_assoc]⟩
        split_ifs with hba
        · subst hba
          exact ⟨K.leftQuotient [b], Or.inr (mem_quotientSet.mpr ⟨[b], rfl⟩),
            Q'.leftQuotient [b], hQ'a, rfl⟩
        · by_cases hKb0 : K.leftQuotient [b] = 0
          · rw [hKb0, zero_mul, add_zero]
            exact ⟨1, Or.inl rfl, Q'.leftQuotient [b], hQ'b, by simp⟩
          · have hKbne : ∃ w, w ∈ K.leftQuotient [b] := by
              by_contra hE; push Not at hE; apply hKb0; ext w; simp [hE w]
            rcases two_quotients_for_ideals I hQ'b hQ'a with hle | hle
            · refine ⟨K.leftQuotient [b], Or.inr (mem_quotientSet.mpr ⟨[b], rfl⟩),
                Q'.leftQuotient [a], hQ'a, ?_⟩
              apply le_antisymm
              · intro y hy
                rcases hy with hy | hy
                · exact le_mul_of_isDownwardClosed_nonempty
                    (isDownwardClosed_leftQuotient hK [b]) hKbne
                    (singleSubst_mono le_rfl hle hy)
                · exact hy
              · intro y hy; exact Or.inr hy
            · by_cases heq : Q'.leftQuotient [a] = Q'.leftQuotient [b]
              · refine ⟨K.leftQuotient [b], Or.inr (mem_quotientSet.mpr ⟨[b], rfl⟩),
                  Q'.leftQuotient [a], hQ'a, ?_⟩
                rw [heq]
                apply le_antisymm
                · intro y hy
                  rcases hy with hy | hy
                  · exact le_mul_of_isDownwardClosed_nonempty
                      (isDownwardClosed_leftQuotient hK [b]) hKbne hy
                  · exact hy
                · intro y hy; exact Or.inr hy
              · have hlt : Q'.leftQuotient [a] < Q'.leftQuotient [b] := lt_of_le_of_ne hle heq
                rcases mem_quotientSet.mp hQ' with ⟨z, hz⟩
                rcases leftQuotient_atomProduct_eq_suffix I z with h0 | ⟨J, -, hJ⟩
                · rw [← hz, h0] at hlt
                  have h0' : ∀ c : α, (0 : Language α).leftQuotient [c] = 0 := fun c ↦ by
                    ext y; simp [Language.mem_leftQuotient]
                  rw [h0' a, h0' b] at hlt
                  exact absurd hlt (lt_irrefl _)
                · have hQ'J : Q' = AtomProduct.eval J := hz.symm.trans hJ
                  have hqa : (Q'.leftQuotient [b]).leftQuotient [a] = Q'.leftQuotient [a] := by
                    rw [hQ'J] at hlt ⊢
                    exact leftQuotient_atomProduct_char_of_lt J hlt
                  refine ⟨1, Or.inl rfl, Q'.leftQuotient [b], hQ'b, ?_⟩
                  rw [one_mul]
                  apply le_antisymm
                  · intro y hy
                    rcases hy with hy | hy
                    · exact hy
                    · have hsub1 : K.leftQuotient [b] * singleSubst a K (Q'.leftQuotient [a]) ≤
                          (singleSubst a K (Q'.leftQuotient [b])).leftQuotient [b] := by
                        rw [leftQuotient_singleSubst_char
                          (isDownwardClosed_leftQuotient hQ'_dc [b]) a b]
                        simp only [hba, ↓reduceIte, hqa]
                        intro w hw; exact Or.inr hw
                      have hsub2 : (singleSubst a K (Q'.leftQuotient [b])).leftQuotient [b] ≤
                          singleSubst a K (Q'.leftQuotient [b]) :=
                        le_of_mem_quotientSet_of_isDownwardClosed
                          (isDownwardClosed_singleSubst
                            (isDownwardClosed_leftQuotient hQ'_dc [b]) hK a)
                          (mem_quotientSet.mpr ⟨[b], rfl⟩)
                      exact hsub2 (hsub1 hy)
                  · intro y hy; exact Or.inl hy
      · have hP'bne : ∃ w, w ∈ P'.leftQuotient [b] := by
          by_contra hE; push Not at hE; apply hP'b; ext w; simp [hE w]
        have hP'b_mem : P'.leftQuotient [b] ∈ insert (1 : Language α) (quotientSet K) := by
          rcases hP' with rfl | hPK
          · exfalso; apply hP'b; ext y; simp [Language.mem_leftQuotient, Language.mem_one]
          · right
            rcases mem_quotientSet.mp hPK with ⟨z, rfl⟩
            exact mem_quotientSet.mpr
              ⟨z ++ [b], by ext y; simp [Language.mem_leftQuotient, List.append_assoc]⟩
        refine ⟨P'.leftQuotient [b], hP'b_mem, Q', hQ', ?_⟩
        apply le_antisymm
        · intro y hy
          rcases hy with hy | hy
          · exact hy
          · have hsub : (singleSubst a K Q').leftQuotient [b] ≤ singleSubst a K Q' :=
              le_of_mem_quotientSet_of_isDownwardClosed
                (isDownwardClosed_singleSubst hQ'_dc hK a) (mem_quotientSet.mpr ⟨[b], rfl⟩)
            exact le_mul_of_isDownwardClosed_nonempty
              (isDownwardClosed_leftQuotient hP'_dc [b]) hP'bne (hsub hy)
        · intro y hy; exact Or.inl hy

/-- Sharp Theorem `thm_productstate` (`main.tex:975-998`): for any product of atoms `I` and
downward-closed `K` with finite quotient sets, if `K ≠ 0` (or `⟦I⟧ ≠ ⊤`), then
`κ(I^{a ← K}) ≤ κ(K) * κ(I)`. -/
theorem quotientComplexity_singleSubst_atomProduct_le [DecidableEq α] (I : AtomProduct α)
    {K : Language α} (hK : IsDownwardClosed K)
    (hIfin : (quotientSet (AtomProduct.eval I)).Finite) (hKfin : (quotientSet K).Finite)
    (a : α) (hKne : (∃ w, w ∈ K) ∨ AtomProduct.eval I ≠ ⊤) :
    quotientComplexity (singleSubst a K (AtomProduct.eval I)) ≤
      quotientComplexity K * quotientComplexity (AtomProduct.eval I) := by
  by_cases hKtop : K = ⊤
  · subst hKtop
    rw [quotientComplexity_top, one_mul]
    by_cases haI : a ∈ langAlphabet (AtomProduct.eval I)
    · have htop : singleSubst a ⊤ (AtomProduct.eval I) = ⊤ := by
        rcases mem_langAlphabet.mp haI with ⟨w, hw, haw⟩
        have ha_mem : [a] ∈ AtomProduct.eval I :=
          isDownwardClosed_iff.mp (AtomProduct.isDownwardClosed_eval I)
            (List.singleton_sublist.mpr haw) hw
        ext z
        refine iff_of_true ?_ trivial
        exact mem_singleSubst.mpr
          ⟨[a], ha_mem, by rw [substWord_singleton]; simp only [↓reduceIte]; trivial⟩
      rw [htop, quotientComplexity_top]
      have hIpos : 1 ≤ quotientComplexity (AtomProduct.eval I) := by
        rw [quotientComplexity_eq_ncard]
        exact Nat.one_le_iff_ne_zero.mpr
          ((Set.ncard_pos hIfin).mpr ⟨_, self_mem_quotientSet _⟩).ne'
      exact hIpos
    · rw [singleSubst_eq_self_of_not_mem_langAlphabet haI ⊤]
  · by_cases hItop : AtomProduct.eval I = ⊤
    · have hKne' : ∃ w, w ∈ K := hKne.resolve_right (not_not.mpr hItop)
      rw [hItop]
      have hK0 : (0 : Language α) ∈ quotientSet K :=
        (zero_mem_quotientSet_iff_of_isDownwardClosed hK).mpr hKtop
      have hK_ne_0 : K ≠ 0 := fun h ↦ by rcases hKne' with ⟨w, hw⟩; rw [h] at hw; exact hw
      have hKge2 : 2 ≤ quotientComplexity K := by
        rw [quotientComplexity_eq_ncard]
        have hsub : ({K, 0} : Set (Language α)) ⊆ quotientSet K := by
          intro R hR
          rcases hR with rfl | rfl
          · exact self_mem_quotientSet _
          · exact hK0
        calc
          2 = ({K, 0} : Set (Language α)).ncard := (Set.ncard_pair hK_ne_0).symm
          _ ≤ (quotientSet K).ncard := Set.ncard_le_ncard hsub hKfin
      rw [quotientComplexity_top, mul_one]
      by_cases haK : a ∈ langAlphabet K
      · have htop : singleSubst a K (⊤ : Language α) = ⊤ := by
          rcases mem_langAlphabet.mp haK with ⟨w, hw, haw⟩
          have ha_mem : [a] ∈ K :=
            isDownwardClosed_iff.mp hK (List.singleton_sublist.mpr haw) hw
          ext z
          refine iff_of_true ?_ trivial
          refine mem_singleSubst.mpr ⟨z, trivial, ?_⟩
          induction z with
          | nil => rw [substWord_nil, Language.mem_one]
          | cons c zs ih =>
            rw [substWord_cons, Language.mem_mul]
            by_cases hca : c = a
            · subst hca; exact ⟨[c], by simp [ha_mem], zs, ih, rfl⟩
            · exact ⟨[c], by simp [hca], zs, ih, rfl⟩
        rw [htop, quotientComplexity_top]; omega
      · have havoid : singleSubst a K (⊤ : Language α) = avoidLang a := by
          ext z
          rw [mem_singleSubst, mem_avoidLang]
          constructor
          · rintro ⟨w, -, hzw⟩
            clear hKne' hK0 hKge2 hK_ne_0 hItop hIfin
            induction w generalizing z with
            | nil => rw [substWord_nil, Language.mem_one] at hzw; simp [hzw]
            | cons c ws ih =>
              rw [substWord_cons, Language.mem_mul] at hzw
              rcases hzw with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
              rw [List.mem_append, not_or]
              refine ⟨?_, ih z₂ hz₂⟩
              by_cases hca : c = a
              · simp only [hca, ↓reduceIte] at hz₁
                exact fun h ↦ haK (mem_langAlphabet.mpr ⟨z₁, hz₁, h⟩)
              · simp only [hca, ↓reduceIte] at hz₁
                have hz₁' : z₁ = [c] := hz₁
                subst hz₁'; simp [Ne.symm hca]
          · intro haz
            refine ⟨z, trivial, ?_⟩
            induction z with
            | nil => rw [substWord_nil, Language.mem_one]
            | cons c zs ih =>
              have hca : c ≠ a := fun h ↦ haz (h ▸ List.mem_cons_self)
              have hazs : a ∉ zs := fun h ↦ haz (List.mem_cons_of_mem c h)
              rw [substWord_cons, Language.mem_mul]
              exact ⟨[c], by simp [hca], zs, ih hazs, rfl⟩
        rw [havoid]
        have havoid_card : quotientComplexity (avoidLang a) = 2 := by
          have h := quotientComplexity_boundedCountLang a 0
          have heq : avoidLang a = boundedCountLang a 0 := by
            ext w; simp [List.count_eq_zero]
          rwa [heq]
        rw [havoid_card]; exact hKge2
    · have hI0 : (0 : Language α) ∈ quotientSet (AtomProduct.eval I) :=
        (zero_mem_quotientSet_atomProduct_iff I).mpr hItop
      have hK0 : (0 : Language α) ∈ quotientSet K :=
        (zero_mem_quotientSet_iff_of_isDownwardClosed hK).mpr hKtop
      have hbound := quotientComplexity_le_of_psi_cover hIfin hKfin hI0 hK0
        (singleSubst a K) (singleSubst_zero a K)
        (exists_psi_pair_of_atomProduct I hK a)
      rw [mul_comm]
      exact hbound.1.trans hbound.2


end Papers.arxiv_2407_10355

end
