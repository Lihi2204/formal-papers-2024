module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon Códamo, Plamen Koshlukov, "WEAK
   $G$-IDENTITIES FOR THE PAIR $(M_2( \mathbb{C}),sl_2( \mathbb{C}))$", arXiv:2402.13986,
   https://arxiv.org/abs/2402.13986, DOI: https://doi.org/10.1007/s10468-024-10309-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13986.DihedralBasis

import Mathlib.Data.List.Sort
import Mathlib.Tactic.NoncommRing

/-!
# Quotient Spanning by Normal-Form Dihedral Monomials (`\label{Lema10}`)

This module formalizes Lemma 10 (`\label{Lema10}`) of Códamo and Koshlukov (`arXiv:2402.13986`),
proving that for $n \ge 3$ and any primitive $n$-th root of unity $\omega \in \mathbb{C}$, the
quotient $\mathbb{C}\langle X; D_n \rangle / I$ modulo the weak $D_n$-ideal
`I = FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)` is spanned over $\mathbb{C}$ by the
normal-form monomials `dihedralNormalBasis n ω` satisfying conditions $(\mathcal{B}_1)$--
$(\mathcal{B}_5)$:

1. **Skeleton conditions and variable permutation (`SkelB1`, `SkelB2`, `SkelB3`)**: shows that
   once an off-diagonal word satisfies $(\mathcal{B}_1)$--$(\mathcal{B}_3)$, its positive and
   negative variable indices can be sorted into non-decreasing order using identities (7) and (10)
   modulo $I$, yielding $(\mathcal{B}_4)$ and $(\mathcal{B}_5)$.
2. **Eliminating $(\mathcal{B}_1)$--$(\mathcal{B}_3)$ violations**: eliminates adjacent invalid
   pairs via identities (5)--(6) and (9), removes opposite `h e_s` / `h e_{-s}` pairs via
   identities (8)--(9), and moves `h e_β` past `e_β e_{-β}` triples via identity (9).
3. **Full quotient spanning (`span_quotient_dihedralNormalBasis_eq_top`)**: combines even-variable
   commutation (identities (2) and (4)) with the generator decompositions for $x^{r_m}$ and
   $x^{sr_m}$ (identities (1) and (3)) to conclude spanning of the quotient.

## Main declarations

- `span_quotient_dihedralNormalBasis_eq_top`.

## Source correspondence

- Lemma 13 (`main.tex`, lines 318–356):
  `span_quotient_dihedralNormalBasis_eq_top`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13986

open Matrix

section QuotientSpanningLemma10

private def dihedralSignVars (s : DihedralSign) (w : List DihedralOffLetter) : List ℕ :=
  (w.filter fun l ↦ decide (l.2.1 = s)).map fun l ↦ l.2.2

private def offSkel (w : List DihedralOffLetter) : List (Bool × DihedralSign) :=
  w.map fun l ↦ (l.1, l.2.1)

private def SkelB1 (ks : List (Bool × DihedralSign)) : Prop :=
  ∀ k₁ ∈ ks, ∀ k₂ ∈ ks, k₁.1 = true → k₂.1 = true → k₁.2 = k₂.2

private def SkelB2 (ks : List (Bool × DihedralSign)) : Prop :=
  ks.Pairwise fun k₁ k₂ ↦ ¬(k₁.1 = true ∧ k₂.1 = false ∧ k₂.2 = k₁.2.opp)

private def SkelB3 (ks : List (Bool × DihedralSign)) : Prop :=
  ks.IsChain DihedralStepB3

private def countSkelSign (s : DihedralSign) (ks : List (Bool × DihedralSign)) : ℕ :=
  (ks.filter fun k ↦ decide (k.2 = s)).length

private lemma sign_eq_or_eq_opp (s' s : DihedralSign) : s' = s ∨ s' = s.opp := by
  cases s' <;> cases s <;> simp

private lemma sign_opp_ne_self (s : DihedralSign) : s.opp ≠ s := by
  cases s <;> decide

private lemma skel_no_opp_after_true {ks : List (Bool × DihedralSign)} {s : DihedralSign}
    (hb1 : SkelB1 ((true, s) :: ks)) (hb2 : SkelB2 ((true, s) :: ks)) :
    ∀ k ∈ ks, k.2 = s := by
  intro ⟨b, s'⟩ hk
  rcases sign_eq_or_eq_opp s' s with rfl | rfl
  · rfl
  · cases b
    · exact absurd ⟨rfl, rfl, rfl⟩ ((List.pairwise_cons.mp hb2).1 (false, s.opp) hk)
    · exact absurd (hb1 (true, s) List.mem_cons_self (true, s.opp) (List.mem_cons_of_mem _ hk)
        rfl rfl).symm (sign_opp_ne_self s)

private lemma countSkelSign_opp_eq_zero_of_true_head {ks : List (Bool × DihedralSign)}
    {s : DihedralSign} (hb1 : SkelB1 ((true, s) :: ks)) (hb2 : SkelB2 ((true, s) :: ks)) :
    countSkelSign s.opp ks = 0 := by
  rw [countSkelSign, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro k hk
  rw [skel_no_opp_after_true hb1 hb2 k hk]
  simp [(sign_opp_ne_self s).symm]

private def fillSignVars (s : DihedralSign) :
    List (Bool × DihedralSign) → List ℕ → List ℕ → List DihedralOffLetter
  | [], _, _ => []
  | (b, s') :: ks, us, vs =>
    if s' = s then
      match us with
      | u :: us' => (b, s', u) :: fillSignVars s ks us' vs
      | [] => []
    else
      match vs with
      | v :: vs' => (b, s', v) :: fillSignVars s ks us vs'
      | [] => []

private lemma fillSignVars_offSkel (s : DihedralSign) (w : List DihedralOffLetter) :
    fillSignVars s (offSkel w) (dihedralSignVars s w) (dihedralSignVars s.opp w) = w := by
  induction w with
  | nil => rfl
  | cons l ws ih =>
    rcases l with ⟨b, s', x⟩
    rcases sign_eq_or_eq_opp s' s with rfl | rfl
    · have hne : ¬ (s' = s'.opp) := (sign_opp_ne_self s').symm
      simpa [offSkel, dihedralSignVars, fillSignVars, hne] using ih
    · have hne : ¬ (s.opp = s) := sign_opp_ne_self s
      simpa [offSkel, dihedralSignVars, fillSignVars, hne] using ih

private lemma offSkel_and_vars_fillSignVars (s : DihedralSign) :
    ∀ (ks : List (Bool × DihedralSign)) (us vs : List ℕ),
      us.length = countSkelSign s ks → vs.length = countSkelSign s.opp ks →
      offSkel (fillSignVars s ks us vs) = ks ∧
      dihedralSignVars s (fillSignVars s ks us vs) = us ∧
      dihedralSignVars s.opp (fillSignVars s ks us vs) = vs
  | [], [], [], _, _ => ⟨rfl, rfl, rfl⟩
  | [], _ :: _, _, hu, _ => by simp [countSkelSign] at hu
  | [], [], _ :: _, _, hv => by simp [countSkelSign] at hv
  | (b, s') :: ks, us, vs, hu, hv => by
    rcases sign_eq_or_eq_opp s' s with rfl | rfl
    · have hne : ¬ (s' = s'.opp) := (sign_opp_ne_self s').symm
      cases us with
      | nil => simp [countSkelSign] at hu
      | cons u us' =>
        have hu' : us'.length = countSkelSign s' ks := by simpa [countSkelSign] using hu
        have hv' : vs.length = countSkelSign s'.opp ks := by simpa [countSkelSign, hne] using hv
        obtain ⟨h1, h2, h3⟩ := offSkel_and_vars_fillSignVars s' ks us' vs hu' hv'
        simp [offSkel, dihedralSignVars] at h1 h2 h3
        simp [fillSignVars, offSkel, dihedralSignVars, hne, h1, h2, h3]
    · have hne : ¬ (s.opp = s) := sign_opp_ne_self s
      cases vs with
      | nil => simp [countSkelSign] at hv
      | cons v vs' =>
        have hu' : us.length = countSkelSign s ks := by simpa [countSkelSign, hne] using hu
        have hv' : vs'.length = countSkelSign s.opp ks := by simpa [countSkelSign] using hv
        obtain ⟨h1, h2, h3⟩ := offSkel_and_vars_fillSignVars s ks us vs' hu' hv'
        simp [offSkel, dihedralSignVars] at h1 h2 h3
        simp [fillSignVars, offSkel, dihedralSignVars, hne, h1, h2, h3]

private lemma isChain_of_pairwise {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → l.IsChain R
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: b :: _, h =>
    .cons_cons ((List.pairwise_cons.mp h).1 b List.mem_cons_self)
      (isChain_of_pairwise (List.pairwise_cons.mp h).2)

private lemma pairwise_sign_of_vars_sorted (s : DihedralSign) :
    ∀ {w : List DihedralOffLetter},
      (dihedralSignVars s w).Pairwise (· ≤ ·) →
      w.Pairwise fun l₁ l₂ ↦ l₁.2.1 = s → l₂.2.1 = s → l₁.2.2 ≤ l₂.2.2
  | [], _ => .nil
  | ⟨b, s', x⟩ :: ws, h => by
    rcases sign_eq_or_eq_opp s' s with rfl | rfl
    · have h' : (x :: dihedralSignVars s' ws).Pairwise (· ≤ ·) := by
        simpa [dihedralSignVars] using h
      rw [List.pairwise_cons] at h'
      refine List.pairwise_cons.mpr ⟨fun l₂ hl₂ _ hs₂ ↦ h'.1 l₂.2.2 ?_,
        pairwise_sign_of_vars_sorted s' h'.2⟩
      exact List.mem_map.mpr ⟨l₂, List.mem_filter.mpr ⟨hl₂, decide_eq_true hs₂⟩, rfl⟩
    · have hne : ¬ (s.opp = s) := sign_opp_ne_self s
      have h' : (dihedralSignVars s ws).Pairwise (· ≤ ·) := by
        simpa [dihedralSignVars, hne] using h
      exact List.pairwise_cons.mpr
        ⟨fun _ _ hs₁ ↦ absurd hs₁ hne, pairwise_sign_of_vars_sorted s h'⟩

private lemma isChain_map_of_isChain {α β : Type*} (f : α → β) {R : β → β → Prop} :
    ∀ {l : List α}, (l.map f).IsChain R → l.IsChain fun x y ↦ R (f x) (f y)
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: _ :: _, h =>
    .cons_cons (List.isChain_cons_cons.mp h).1
      (isChain_map_of_isChain f (List.isChain_cons_cons.mp h).2)

private lemma valid_of_skel_and_vars_sorted {w : List DihedralOffLetter}
    (hb1 : SkelB1 (offSkel w)) (hb2 : SkelB2 (offSkel w)) (hb3 : SkelB3 (offSkel w))
    (hpos : (dihedralSignVars .pos w).Pairwise (· ≤ ·))
    (hneg : (dihedralSignVars .neg w).Pairwise (· ≤ ·)) :
    IsDihedralValidOffWord w := by
  have hp_pos := pairwise_sign_of_vars_sorted .pos hpos
  have hp_neg := pairwise_sign_of_vars_sorted .neg hneg
  have hp_same : w.Pairwise fun l₁ l₂ ↦ l₁.2.1 = l₂.2.1 → l₁.2.2 ≤ l₂.2.2 := by
    rw [List.pairwise_iff_getElem] at hp_pos hp_neg ⊢
    intro i j hi hj hij hs
    cases hsi : w[i].2.1
    · exact hp_pos i j hi hj hij hsi (hs.symm.trans hsi)
    · exact hp_neg i j hi hj hij hsi (hs.symm.trans hsi)
  change (w.map fun l : DihedralOffLetter ↦ (l.1, l.2.1)).IsChain DihedralStepB3 at hb3
  refine ⟨?_, ?_, isChain_map_of_isChain (fun l : DihedralOffLetter ↦ (l.1, l.2.1)) hb3,
    hp_same.imp (fun h _ hs ↦ h hs), isChain_of_pairwise hp_same⟩
  · intro l₁ hl₁ l₂ hl₂ ht₁ ht₂
    exact hb1 (l₁.1, l₁.2.1) (List.mem_map_of_mem hl₁) (l₂.1, l₂.2.1) (List.mem_map_of_mem hl₂)
      ht₁ ht₂
  · exact List.pairwise_map.mp hb2

private noncomputable def idealSubmod (n : ℕ) (ω : ℂ) :
    Submodule ℂ (FreeAlgebra ℂ (ℕ × DihedralGroup n)) :=
  (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).asIdeal.restrictScalars ℂ

private lemma mem_idealSubmod_iff {n : ℕ} {ω : ℂ} {f : FreeAlgebra ℂ (ℕ × DihedralGroup n)} :
    f ∈ idealSubmod n ω ↔ f ∈ FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
  simp [idealSubmod]

private lemma mem_sup_of_sub_mem {n : ℕ} {ω : ℂ}
    {K : Submodule ℂ (FreeAlgebra ℂ (ℕ × DihedralGroup n))}
    {f g : FreeAlgebra ℂ (ℕ × DihedralGroup n)}
    (hsub : f - g ∈ FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω))
    (hg : g ∈ idealSubmod n ω ⊔ K) :
    f ∈ idealSubmod n ω ⊔ K := by
  have hmem : f - g ∈ idealSubmod n ω ⊔ K :=
    Submodule.mem_sup_left (mem_idealSubmod_iff.mpr hsub)
  simpa [sub_add_cancel] using Submodule.add_mem _ hmem hg

private lemma offWord_congr_mem {n : ℕ} {ω : ℂ} (pre mid₁ mid₂ post : List DihedralOffLetter)
    (hmid : dihedralOffWordPoly n ω mid₁ - dihedralOffWordPoly n ω mid₂ ∈
      FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)) :
    dihedralOffWordPoly n ω (pre ++ mid₁ ++ post) -
      dihedralOffWordPoly n ω (pre ++ mid₂ ++ post) ∈
      FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
  have h1 := (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).mul_mem_left
    (dihedralOffWordPoly n ω pre) _ hmid
  have h2 := (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).mul_mem_right
    _ (dihedralOffWordPoly n ω post) h1
  simpa [dihedralOffWordPoly_append, mul_sub, sub_mul, mul_assoc] using h2

private lemma fillSignVars_cons_congr {n : ℕ} {ω : ℂ} (s : DihedralSign) (u : ℕ)
    {us₁ us₂ : List ℕ} :
    ∀ (ks : List (Bool × DihedralSign)) (vs : List ℕ),
      (∀ (ks' : List (Bool × DihedralSign)) (vs' : List ℕ),
        SkelB1 ks' → SkelB2 ks' → SkelB3 ks' →
        us₁.length = countSkelSign s ks' → vs'.length = countSkelSign s.opp ks' →
        dihedralOffWordPoly n ω (fillSignVars s ks' us₁ vs') -
          dihedralOffWordPoly n ω (fillSignVars s ks' us₂ vs') ∈
          FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)) →
      SkelB1 ks → SkelB2 ks → SkelB3 ks →
      (u :: us₁).length = countSkelSign s ks → vs.length = countSkelSign s.opp ks →
      dihedralOffWordPoly n ω (fillSignVars s ks (u :: us₁) vs) -
        dihedralOffWordPoly n ω (fillSignVars s ks (u :: us₂) vs) ∈
        FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)
  | [], _, _, _, _, _, hu, _ => by simp [countSkelSign] at hu
  | (b, s') :: ks', vs, ih_perm, hb1, hb2, hb3, hu, hv => by
    have hb1' : SkelB1 ks' := fun k₁ hk₁ k₂ hk₂ ↦
      hb1 k₁ (List.mem_cons_of_mem _ hk₁) k₂ (List.mem_cons_of_mem _ hk₂)
    have hb2' : SkelB2 ks' := (List.pairwise_cons.mp hb2).2
    have hb3' : SkelB3 ks' := hb3.tail
    rcases sign_eq_or_eq_opp s' s with hs | hs
    · subst hs
      have hne : ¬ (s' = s'.opp) := (sign_opp_ne_self s').symm
      have hu' : us₁.length = countSkelSign s' ks' := by simpa [countSkelSign] using hu
      have hv' : vs.length = countSkelSign s'.opp ks' := by simpa [countSkelSign, hne] using hv
      have htail := ih_perm ks' vs hb1' hb2' hb3' hu' hv'
      have hm := (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).mul_mem_left
        (dihedralOffLetterPoly n ω (b, s', u)) _ htail
      simpa [fillSignVars, mul_sub] using hm
    · subst hs
      have hne : ¬ (s.opp = s) := sign_opp_ne_self s
      cases vs with
      | nil => simp [countSkelSign] at hv
      | cons v vs' =>
        have hu' : (u :: us₁).length = countSkelSign s ks' := by
          simpa [countSkelSign, hne] using hu
        have hv' : vs'.length = countSkelSign s.opp ks' := by simpa [countSkelSign] using hv
        have hrec := fillSignVars_cons_congr s u ks' vs' ih_perm hb1' hb2' hb3' hu' hv'
        have hm := (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).mul_mem_left
          (dihedralOffLetterPoly n ω (b, s.opp, v)) _ hrec
        simpa [fillSignVars, hne, mul_sub] using hm

private lemma fillSignVars_swap_head {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (s : DihedralSign) (x₁ x₂ : ℕ) (us : List ℕ) :
    ∀ (ks : List (Bool × DihedralSign)) (vs : List ℕ),
      SkelB1 ks → SkelB2 ks → SkelB3 ks →
      (x₁ :: x₂ :: us).length = countSkelSign s ks → vs.length = countSkelSign s.opp ks →
      dihedralOffWordPoly n ω (fillSignVars s ks (x₁ :: x₂ :: us) vs) -
        dihedralOffWordPoly n ω (fillSignVars s ks (x₂ :: x₁ :: us) vs) ∈
        FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)
  | [], _, _, _, _, hu, _ => by simp [countSkelSign] at hu
  | (b₁, s₁) :: ks', vs, hb1, hb2, hb3, hu, hv => by
    have hb1' : SkelB1 ks' := fun k₁ hk₁ k₂ hk₂ ↦
      hb1 k₁ (List.mem_cons_of_mem _ hk₁) k₂ (List.mem_cons_of_mem _ hk₂)
    have hb2' : SkelB2 ks' := (List.pairwise_cons.mp hb2).2
    have hb3' : SkelB3 ks' := hb3.tail
    rcases sign_eq_or_eq_opp s₁ s with rfl | rfl
    · cases ks' with
      | nil => simp [countSkelSign] at hu
      | cons k₂ ks'' =>
        rcases k₂ with ⟨b₂, s₂⟩
        have hstep₁ : DihedralStepB3 (b₁, s₁) (b₂, s₂) := (List.isChain_cons_cons.mp hb3).1
        rcases sign_eq_or_eq_opp s₂ s₁ with rfl | rfl
        · have hb_ne : b₁ ≠ b₂ := by
            cases b₁ <;> cases b₂
            · simp only [dihedralStepB3_false_iff, Bool.false_eq_true, false_and, or_false,
                true_and] at hstep₁
              exact absurd hstep₁ (sign_opp_ne_self s₂).symm
            · simp
            · simp
            · exact absurd (dihedralStepB3_true_iff _ _ |>.mp hstep₁).1 Bool.noConfusion
          have hswap := dihedral_id10_both_mem hn hω hb_ne s₂ x₁ x₂
          have hm := (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).mul_mem_right
            _ (dihedralOffWordPoly n ω (fillSignVars s₂ ks'' us vs)) hswap
          simpa only [fillSignVars, ↓reduceIte, dihedralOffWordPoly_cons, dihedralOffLetterPoly_mk,
            sub_mul, mul_assoc] using hm
        · have hne : ¬ (s₁.opp = s₁) := sign_opp_ne_self s₁
          have hb₁_false : b₁ = false := by
            cases b₁
            · rfl
            · simp [hne] at hstep₁
          subst hb₁_false
          have hb₂_false : b₂ = false := by
            cases b₂
            · rfl
            · simp [hne] at hstep₁
          subst hb₂_false
          cases vs with
          | nil => simp [countSkelSign, (sign_opp_ne_self s₁).symm] at hv
          | cons y vs' =>
            cases ks'' with
            | nil => simp [countSkelSign, hne] at hu
            | cons k₃ ks''' =>
              rcases k₃ with ⟨b₃, s₃⟩
              have hstep₂ : DihedralStepB3 (false, s₁.opp) (b₃, s₃) :=
                (List.isChain_cons_cons.mp hb3').1
              rcases sign_eq_or_eq_opp s₃ s₁ with hs₃ | hs₃
              · rw [hs₃] at hstep₂ ⊢
                have hswap := dihedral_id7_mem ω false b₃ s₁ x₁ x₂
                  (dihedralSignedOp_mem_freeLieGSubalgebra n ω false s₁.opp y)
                have hm := (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).mul_mem_right
                  _ (dihedralOffWordPoly n ω (fillSignVars s₁ ks''' us vs')) hswap
                simpa only [fillSignVars, ↓reduceIte, hne, dihedralOffWordPoly_cons,
                  dihedralOffLetterPoly_mk, sub_mul, mul_assoc] using hm
              · rw [hs₃] at hb1' hb2' hstep₂ hu ⊢
                have hb₃_true : b₃ = true := by
                  cases b₃
                  · rw [dihedralStepB3_false_iff, DihedralSign.opp_opp] at hstep₂
                    simp only [Bool.false_eq_true, false_and, or_false, true_and] at hstep₂
                    exact absurd hstep₂ hne
                  · rfl
                subst hb₃_true
                have hb1'' : SkelB1 ((true, s₁.opp) :: ks''') := fun p₁ hp₁ p₂ hp₂ ↦
                  hb1' p₁ (List.mem_cons_of_mem _ hp₁) p₂ (List.mem_cons_of_mem _ hp₂)
                have hb2'' : SkelB2 ((true, s₁.opp) :: ks''') := (List.pairwise_cons.mp hb2').2
                have hz := countSkelSign_opp_eq_zero_of_true_head hb1'' hb2''
                simp only [DihedralSign.opp_opp, countSkelSign] at hz
                simp [countSkelSign, hne, hz] at hu
    · have hne : ¬ (s.opp = s) := sign_opp_ne_self s
      cases vs with
      | nil => simp [countSkelSign] at hv
      | cons v vs' =>
        have hu' : (x₁ :: x₂ :: us).length = countSkelSign s ks' := by
          simpa [countSkelSign, hne] using hu
        have hv' : vs'.length = countSkelSign s.opp ks' := by simpa [countSkelSign] using hv
        have hrec := fillSignVars_swap_head hn hω s x₁ x₂ us ks' vs' hb1' hb2' hb3' hu' hv'
        have hm := (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).mul_mem_left
          (dihedralOffLetterPoly n ω (b₁, s.opp, v)) _ hrec
        simpa [fillSignVars, hne, mul_sub] using hm

private lemma fillSignVars_perm_congr {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (s : DihedralSign) {us₁ us₂ : List ℕ} (hp : us₁.Perm us₂) :
    ∀ (ks : List (Bool × DihedralSign)) (vs : List ℕ),
      SkelB1 ks → SkelB2 ks → SkelB3 ks →
      us₁.length = countSkelSign s ks → vs.length = countSkelSign s.opp ks →
      dihedralOffWordPoly n ω (fillSignVars s ks us₁ vs) -
        dihedralOffWordPoly n ω (fillSignVars s ks us₂ vs) ∈
        FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
  induction hp with
  | nil => intros; rw [sub_self]; exact (FreeAlgebra.weakGTIdealSpan ℂ _).zero_mem
  | cons u _ ih =>
    intro ks vs hb1 hb2 hb3 hu hv
    exact fillSignVars_cons_congr s u ks vs ih hb1 hb2 hb3 hu hv
  | swap x₁ x₂ l =>
    intro ks vs hb1 hb2 hb3 hu hv
    exact fillSignVars_swap_head hn hω s x₂ x₁ l ks vs hb1 hb2 hb3 hu hv
  | trans hp₁ _ ih₁ ih₂ =>
    intro ks vs hb1 hb2 hb3 hu hv
    have h₁ := ih₁ ks vs hb1 hb2 hb3 hu hv
    have h₂ := ih₂ ks vs hb1 hb2 hb3 (hp₁.length_eq.symm.trans hu) hv
    simpa [sub_add_sub_cancel] using (FreeAlgebra.weakGTIdealSpan ℂ _).add_mem h₁ h₂

private noncomputable def validOffSpan (n : ℕ) (ω : ℂ) :
    Submodule ℂ (FreeAlgebra ℂ (ℕ × DihedralGroup n)) :=
  idealSubmod n ω ⊔
    Submodule.span ℂ {f | ∃ v, IsDihedralValidOffWord v ∧ dihedralOffWordPoly n ω v = f}

private lemma b123_mem_validOffSpan {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) {w : List DihedralOffLetter}
    (hb1 : SkelB1 (offSkel w)) (hb2 : SkelB2 (offSkel w)) (hb3 : SkelB3 (offSkel w)) :
    dihedralOffWordPoly n ω w ∈ validOffSpan n ω := by
  let ks := offSkel w
  let ps := dihedralSignVars .pos w
  let ns := dihedralSignVars .neg w
  let ps' := ps.insertionSort (· ≤ ·)
  let ns' := ns.insertionSort (· ≤ ·)
  have hps_len : ps.length = countSkelSign .pos ks := by
    simp [ps, ks, dihedralSignVars, countSkelSign, offSkel, List.filter_map, Function.comp_def]
  have hns_len : ns.length = countSkelSign .neg ks := by
    simp [ns, ks, dihedralSignVars, countSkelSign, offSkel, List.filter_map, Function.comp_def]
  have hps'_len : ps'.length = countSkelSign .pos ks :=
    (List.perm_insertionSort (· ≤ ·) ps).length_eq.trans hps_len
  have hns'_len : ns'.length = countSkelSign .neg ks :=
    (List.perm_insertionSort (· ≤ ·) ns).length_eq.trans hns_len
  let w₁ := fillSignVars .pos ks ps' ns
  have hw₁_eq : dihedralOffWordPoly n ω w - dihedralOffWordPoly n ω w₁ ∈
      FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
    have hw_fill : w = fillSignVars .pos ks ps ns := (fillSignVars_offSkel .pos w).symm
    have hperm := fillSignVars_perm_congr hn hω .pos (List.perm_insertionSort (· ≤ ·) ps).symm
      ks ns hb1 hb2 hb3 hps_len hns_len
    rwa [← hw_fill] at hperm
  obtain ⟨hks₁, hps₁, hns₁⟩ := offSkel_and_vars_fillSignVars .pos ks ps' ns hps'_len hns_len
  let w₂ := fillSignVars .neg ks ns' ps'
  have hw₂_eq : dihedralOffWordPoly n ω w₁ - dihedralOffWordPoly n ω w₂ ∈
      FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
    have hw₁_fill : w₁ = fillSignVars .neg ks ns ps' := by
      have h := (fillSignVars_offSkel .neg w₁).symm
      rw [show DihedralSign.pos.opp = DihedralSign.neg from rfl] at hns₁
      rw [show DihedralSign.neg.opp = DihedralSign.pos from rfl] at h
      simpa only [w₁, hks₁, hns₁, hps₁] using h
    have hperm := fillSignVars_perm_congr hn hω .neg (List.perm_insertionSort (· ≤ ·) ns).symm
      ks ps' hb1 hb2 hb3 hns_len hps'_len
    rwa [← hw₁_fill] at hperm
  obtain ⟨hks₂, hns₂, hps₂⟩ := offSkel_and_vars_fillSignVars .neg ks ns' ps' hns'_len hps'_len
  have hw₂_valid : IsDihedralValidOffWord w₂ := by
    refine valid_of_skel_and_vars_sorted (by rwa [hks₂]) (by rwa [hks₂]) (by rwa [hks₂]) ?_ ?_
    · rw [show DihedralSign.pos = DihedralSign.neg.opp from rfl, hps₂]
      exact List.pairwise_insertionSort (· ≤ ·) ps
    · rw [hns₂]
      exact List.pairwise_insertionSort (· ≤ ·) ns
  refine mem_sup_of_sub_mem hw₁_eq (mem_sup_of_sub_mem hw₂_eq ?_)
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨w₂, hw₂_valid, rfl⟩)

private def countFalseSign (s : DihedralSign) (w : List DihedralOffLetter) : ℕ :=
  (w.filter fun l ↦ (!l.1) && decide (l.2.1 = s)).length

private def invB2 (β : DihedralSign) : List DihedralOffLetter → ℕ
  | [] => 0
  | l :: ws =>
    (if l.1 = true ∧ l.2.1 = β then countFalseSign β.opp ws else 0) + invB2 β ws

private lemma invB2_append (β : DihedralSign) (w₁ w₂ : List DihedralOffLetter) :
    invB2 β (w₁ ++ w₂) = invB2 β w₁ + invB2 β w₂ +
      (w₁.filter fun l ↦ l.1 && decide (l.2.1 = β)).length * countFalseSign β.opp w₂ := by
  induction w₁ with
  | nil => simp [invB2]
  | cons l ws ih =>
    have hcf : countFalseSign β.opp (ws ++ w₂) =
        countFalseSign β.opp ws + countFalseSign β.opp w₂ := by
      simp [countFalseSign, List.filter_append]
    by_cases hl : l.1 = true ∧ l.2.1 = β
    · rcases l with ⟨b, s, x⟩; rcases hl with ⟨rfl, rfl⟩
      simp only [invB2, true_and, ↓reduceIte, List.cons_append, hcf, ih, List.filter_cons,
        decide_true, Bool.and_self, List.length_cons]
      ring
    · have hlf : (l.1 && decide (l.2.1 = β)) = false := by
        rcases l with ⟨b, s, x⟩; cases b <;>
          simp only [Bool.false_and, Bool.true_and, decide_eq_false_iff_not, Bool.false_eq_true,
            false_and, not_false_eq_true, true_and] at hl ⊢
        exact hl
      simp only [invB2, hl, ↓reduceIte, List.cons_append, ih, List.filter_cons, hlf]
      simp [Nat.add_assoc]

private lemma skelB2_of_allTrue_and_invB2_zero {β : DihedralSign} :
    ∀ {w : List DihedralOffLetter},
      (∀ l ∈ w, l.1 = true → l.2.1 = β) → invB2 β w = 0 → SkelB2 (offSkel w)
  | [], _, _ => .nil
  | ⟨b, s, x⟩ :: ws, hall, hinv => by
    have hall' : ∀ l ∈ ws, l.1 = true → l.2.1 = β :=
      fun l hl ↦ hall l (List.mem_cons_of_mem _ hl)
    cases b
    · have hinv' : invB2 β ws = 0 := by simpa [invB2] using hinv
      exact List.pairwise_cons.mpr ⟨fun _ _ ⟨h, _⟩ ↦ Bool.noConfusion h,
        skelB2_of_allTrue_and_invB2_zero hall' hinv'⟩
    · have hs : s = β := hall (true, s, x) List.mem_cons_self rfl
      subst hs
      simp only [invB2, true_and, ↓reduceIte, Nat.add_eq_zero_iff] at hinv
      rcases hinv with ⟨hcf0, hinv'⟩
      rw [countFalseSign, List.length_eq_zero_iff, List.filter_eq_nil_iff] at hcf0
      refine List.pairwise_cons.mpr ⟨?_, skelB2_of_allTrue_and_invB2_zero hall' hinv'⟩
      intro k hk ⟨_, hk2, hk3⟩
      rcases List.mem_map.mp hk with ⟨⟨b₂, s₂, y⟩, hmem, rfl⟩
      dsimp at hk2 hk3; subst hk2 hk3
      exact absurd (by simp) (hcf0 (false, s.opp, y) hmem)

private lemma exists_bad_step_of_not_skelB3 :
    ∀ {w : List DihedralOffLetter}, ¬ SkelB3 (offSkel w) →
      ∃ pre l₁ l₂ post, w = pre ++ [l₁, l₂] ++ post ∧
        ¬ DihedralStepB3 (l₁.1, l₁.2.1) (l₂.1, l₂.2.1)
  | [], h => absurd .nil h
  | [_], h => absurd (.singleton _) h
  | l₁ :: l₂ :: ws, h => by
    by_cases h12 : DihedralStepB3 (l₁.1, l₁.2.1) (l₂.1, l₂.2.1)
    · have htail : ¬ SkelB3 (offSkel (l₂ :: ws)) := fun ht ↦ h (.cons_cons h12 ht)
      obtain ⟨pre, a, b, post, heq, hbad⟩ := exists_bad_step_of_not_skelB3 htail
      exact ⟨l₁ :: pre, a, b, post, by simp [heq], hbad⟩
    · exact ⟨[], l₁, l₂, ws, rfl, h12⟩

private lemma exists_hop_triple {β : DihedralSign} :
    ∀ {w : List DihedralOffLetter},
      SkelB3 (offSkel w) → 0 < invB2 β w →
      ∃ pre x₁ y₁ x₂ post,
        w = pre ++ [(true, β, x₁), (false, β, y₁), (false, β.opp, x₂)] ++ post
  | [], _, h => by simp [invB2] at h
  | l :: ws, hb3, hpos => by
    by_cases hws : 0 < invB2 β ws
    · obtain ⟨pre, x₁, y₁, x₂, post, heq⟩ := exists_hop_triple hb3.tail hws
      exact ⟨l :: pre, x₁, y₁, x₂, post, by simp [heq]⟩
    · have hws0 : invB2 β ws = 0 := Nat.eq_zero_of_not_pos hws
      rcases l with ⟨b, s, x₁⟩
      have hl_true : b = true ∧ s = β := by
        by_contra hnot; simp [invB2, hnot, hws0] at hpos
      have hb : b = true := hl_true.1
      have hs : s = β := hl_true.2
      subst hb
      rw [hs] at *
      simp only [invB2, true_and, ↓reduceIte, hws0, add_zero] at hpos
      cases ws with
      | nil => simp [countFalseSign] at hpos
      | cons l₂ ws' =>
        rcases l₂ with ⟨b₂, s₂, y₁⟩
        have hstep₁ : DihedralStepB3 (true, β) (b₂, s₂) := (List.isChain_cons_cons.mp hb3).1
        rw [dihedralStepB3_true_iff] at hstep₁
        rcases hstep₁ with ⟨hb₂, hs₂⟩
        dsimp only at hb₂ hs₂
        subst hb₂
        rw [hs₂] at hb3 hpos ⊢
        have hcf' : 0 < countFalseSign β.opp ws' := by
          simpa [countFalseSign, (sign_opp_ne_self β).symm] using hpos
        cases ws' with
        | nil => simp [countFalseSign] at hcf'
        | cons l₃ post =>
          rcases l₃ with ⟨b₃, s₃, x₂⟩
          have hstep₂ : DihedralStepB3 (false, β) (b₃, s₃) :=
            (List.isChain_cons_cons.mp hb3.tail).1
          rw [dihedralStepB3_false_iff] at hstep₂
          rcases hstep₂ with ⟨hb₃, hs₃⟩ | ⟨hb₃, hs₃⟩
          · dsimp only at hb₃ hs₃
            subst hb₃
            rw [hs₃]
            exact ⟨[], x₁, y₁, x₂, post, rfl⟩
          · dsimp only at hb₃ hs₃
            subst hb₃
            rw [hs₃] at hcf'
            have hcf_post : 0 < countFalseSign β.opp post := by
              simpa [countFalseSign] using hcf'
            simp only [hs₂, hs₃, invB2, Bool.false_eq_true, false_and, ↓reduceIte, zero_add,
              true_and, Nat.add_eq_zero_iff] at hws0
            omega

private lemma hop_triple_sub_mem {n : ℕ} (ω : ℂ) (β : DihedralSign) (x₁ y₁ x₂ : ℕ) :
    dihedralOffWordPoly n ω [(true, β, x₁), (false, β, y₁), (false, β.opp, x₂)] -
      dihedralOffWordPoly n ω [(false, β.opp, x₂), (false, β, x₁), (true, β, y₁)] ∈
      FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
  have h1 := (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).mul_mem_left
    (dihedralHE n ω (β.toZMod n) x₁) _ (dihedral_id9_mem ω β y₁ x₂)
  have h2 := (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).mul_mem_right
    _ (dihedralHE n ω (β.toZMod n) y₁) (dihedral_id9_mem ω β.opp x₂ x₁)
  have hdiff := (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).sub_mem h1 h2
  convert hdiff using 1
  simp only [dihedralOffWordPoly_cons, dihedralOffWordPoly_nil, mul_one,
    dihedralOffLetterPoly_mk, dihedralSignedOp_true, dihedralSignedOp_false, DihedralSign.opp_opp]
  noncomm_ring

private lemma allTrue_mem_validOffSpan {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (β : DihedralSign) :
    ∀ (m : ℕ) (w : List DihedralOffLetter),
      (∀ l ∈ w, l.1 = true → l.2.1 = β) → invB2 β w = m →
      dihedralOffWordPoly n ω w ∈ validOffSpan n ω
  | m, w, hall, hm => by
    by_cases hb3 : SkelB3 (offSkel w)
    · cases m with
      | zero =>
        have hb1 : SkelB1 (offSkel w) := by
          intro k₁ hk₁ k₂ hk₂ ht₁ ht₂
          rcases List.mem_map.mp hk₁ with ⟨l₁, hl₁, rfl⟩
          rcases List.mem_map.mp hk₂ with ⟨l₂, hl₂, rfl⟩
          exact (hall l₁ hl₁ ht₁).trans (hall l₂ hl₂ ht₂).symm
        exact b123_mem_validOffSpan hn hω hb1 (skelB2_of_allTrue_and_invB2_zero hall hm) hb3
      | succ m' =>
        obtain ⟨pre, x₁, y₁, x₂, post, hw_eq⟩ :=
          exists_hop_triple (β := β) hb3 (by rw [hm]; exact Nat.succ_pos m')
        subst hw_eq
        let w' := pre ++ [(false, β.opp, x₂), (false, β, x₁), (true, β, y₁)] ++ post
        have hcongr := offWord_congr_mem (n := n) (ω := ω) pre
          [(true, β, x₁), (false, β, y₁), (false, β.opp, x₂)]
          [(false, β.opp, x₂), (false, β, x₁), (true, β, y₁)] post
          (hop_triple_sub_mem (n := n) ω β x₁ y₁ x₂)
        have hall' : ∀ l ∈ w', l.1 = true → l.2.1 = β := by
          intro l hl ht
          simp only [w', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with (hl | rfl | rfl | rfl) | hl
          · exact hall l (by simp [hl]) ht
          · cases ht
          · cases ht
          · rfl
          · exact hall l (by simp [hl]) ht
        have hm' : invB2 β w' = m' := by
          have heq1 : invB2 β (pre ++ [(true, β, x₁), (false, β, y₁), (false, β.opp, x₂)] ++ post)
              = invB2 β w' + 1 := by
            simp only [w', invB2_append, invB2, countFalseSign, List.filter_append,
              List.length_append, List.filter_cons, List.filter_nil, Bool.false_eq_true,
              false_and, ↓reduceIte, zero_add, true_and, decide_true, Bool.and_self,
              Bool.not_false, Bool.not_true, Bool.false_and, List.length_cons, List.length_nil,
              sign_opp_ne_self β, (sign_opp_ne_self β).symm, decide_false, Bool.and_false]
            ring
          omega
        exact mem_sup_of_sub_mem hcongr (allTrue_mem_validOffSpan hn hω β m' w' hall' hm')
    · obtain ⟨pre, l₁, l₂, post, rfl, hbad⟩ := exists_bad_step_of_not_skelB3 hb3
      have hnotHH : ¬ (l₁.1 = true ∧ l₂.1 = true ∧ l₂.2.1 = l₁.2.1.opp) := by
        rintro ⟨ht₁, ht₂, hopp⟩
        have hs₁ := hall l₁ (by simp) ht₁
        have hs₂ := hall l₂ (by simp) ht₂
        rw [hs₁, hs₂] at hopp
        exact sign_opp_ne_self β hopp.symm
      have hz := dihedral_zero_step_mem (n := n) ω l₁ l₂ hbad hnotHH
      have hm1 := (FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_left (dihedralOffWordPoly n ω pre) _ hz
      have hm2 := (FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_right _
        (dihedralOffWordPoly n ω post) hm1
      refine Submodule.mem_sup_left (mem_idealSubmod_iff.mpr ?_)
      simpa [dihedralOffWordPoly_append, mul_assoc] using hm2

private def hCount (w : List DihedralOffLetter) : ℕ :=
  (w.filter fun l ↦ l.1).length

private def splitFirstTrue : List DihedralOffLetter →
    Option (List DihedralOffLetter × (DihedralSign × ℕ) × List DihedralOffLetter)
  | [] => none
  | (true, s, x) :: ws => some ([], (s, x), ws)
  | (false, s, x) :: ws =>
    (splitFirstTrue ws).map fun ⟨Y, p, post⟩ ↦ ((false, s, x) :: Y, p, post)

private lemma splitFirstTrue_none_iff {ws : List DihedralOffLetter} :
    splitFirstTrue ws = none ↔ ∀ m ∈ ws, m.1 = false := by
  induction ws with
  | nil => simp [splitFirstTrue]
  | cons m ws ih =>
    rcases m with ⟨_ | _, s, x⟩
    · simp [splitFirstTrue, ih]
    · simp [splitFirstTrue]

private lemma splitFirstTrue_some {ws Y post : List DihedralOffLetter} {p : DihedralSign × ℕ}
    (h : splitFirstTrue ws = some (Y, p, post)) :
    ws = Y ++ [(true, p.1, p.2)] ++ post ∧ ∀ m ∈ Y, m.1 = false := by
  induction ws generalizing Y with
  | nil => simp [splitFirstTrue] at h
  | cons m ws ih =>
    rcases m with ⟨_ | _, s, x⟩
    · simp only [splitFirstTrue, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨Y', p', post'⟩, h', heq⟩
      rcases heq with ⟨rfl, rfl, rfl⟩
      obtain ⟨hws, hfalse⟩ := ih h'
      refine ⟨by simp [hws], fun a ha ↦ ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · exact hfalse a ha'
    · simp only [splitFirstTrue, Option.some.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, fun _ ha ↦ nomatch ha⟩

private lemma exists_opp_true_pair_of_not_skelB1 :
    ∀ {w : List DihedralOffLetter}, ¬ SkelB1 (offSkel w) →
      ∃ pre s x₁ Y x₂ post,
        w = pre ++ [(true, s, x₁)] ++ Y ++ [(true, s.opp, x₂)] ++ post ∧ hCount Y = 0
  | [], h => absurd (fun _ hk ↦ nomatch hk) h
  | l :: ws, h => by
    by_cases hws : SkelB1 (offSkel ws)
    · rcases l with ⟨_ | _, s, x₁⟩
      · refine absurd (fun k₁ hk₁ k₂ hk₂ ht₁ ht₂ ↦ ?_) h
        simp only [offSkel, List.map_cons, List.mem_cons] at hk₁ hk₂
        rcases hk₁ with rfl | hk₁
        · cases ht₁
        · rcases hk₂ with rfl | hk₂
          · cases ht₂
          · exact hws k₁ hk₁ k₂ hk₂ ht₁ ht₂
      · cases hsp : splitFirstTrue ws with
        | none =>
          have hno_true := splitFirstTrue_none_iff.mp hsp
          refine absurd (fun k₁ hk₁ k₂ hk₂ ht₁ ht₂ ↦ ?_) h
          simp only [offSkel, List.map_cons, List.mem_cons] at hk₁ hk₂
          rcases hk₁ with rfl | hk₁ <;> rcases hk₂ with rfl | hk₂
          · rfl
          · rcases List.mem_map.mp hk₂ with ⟨m, hm, rfl⟩; rw [hno_true m hm] at ht₂; cases ht₂
          · rcases List.mem_map.mp hk₁ with ⟨m, hm, rfl⟩; rw [hno_true m hm] at ht₁; cases ht₁
          · exact hws k₁ hk₁ k₂ hk₂ ht₁ ht₂
        | some res =>
          rcases res with ⟨Y, ⟨s₂, x₂⟩, post⟩
          obtain ⟨hws_eq, hYfalse⟩ := splitFirstTrue_some hsp
          have hY0 : hCount Y = 0 := by
            rw [hCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro m hm; simp [hYfalse m hm]
          rcases sign_eq_or_eq_opp s₂ s with hs₂ | hs₂
          · subst hs₂
            refine absurd (fun k₁ hk₁ k₂ hk₂ ht₁ ht₂ ↦ ?_) h
            have hmem₂ : (true, s₂) ∈ offSkel ws := by
              rw [hws_eq]; exact List.mem_map.mpr ⟨(true, s₂, x₂), by simp, rfl⟩
            simp only [offSkel, List.map_cons, List.mem_cons] at hk₁ hk₂
            rcases hk₁ with rfl | hk₁ <;> rcases hk₂ with rfl | hk₂
            · rfl
            · exact hws (true, s₂) hmem₂ k₂ hk₂ rfl ht₂
            · exact hws k₁ hk₁ (true, s₂) hmem₂ ht₁ rfl
            · exact hws k₁ hk₁ k₂ hk₂ ht₁ ht₂
          · subst hs₂
            exact ⟨[], s, x₁, Y, x₂, post, by simp [hws_eq], hY0⟩
    · obtain ⟨pre, s, x₁, Y, x₂, post, rfl, hY⟩ := exists_opp_true_pair_of_not_skelB1 hws
      exact ⟨l :: pre, s, x₁, Y, x₂, post, by simp, hY⟩

private lemma hop_he_left_of_no_h {n : ℕ} (ω : ℂ) (s : DihedralSign) (x₂ : ℕ) :
    ∀ (m : ℕ) (Y : List DihedralOffLetter),
      Y.length ≤ m → hCount Y = 0 → (∀ l ∈ Y, l.1 = false) →
      (∀ l ∈ Y.head?, l.2.1 = s) →
      SkelB3 (offSkel (Y ++ [(true, s.opp, x₂)])) →
      ∃ Y' : List DihedralOffLetter,
        hCount Y' = 0 ∧
        dihedralOffWordPoly n ω (Y ++ [(true, s.opp, x₂)]) -
          dihedralOffWordPoly n ω ((true, s.opp, x₂) :: Y') ∈
          FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)
  | _, [], _, _, _, _, _ => ⟨[], rfl, by simp [(FreeAlgebra.weakGTIdealSpan ℂ _).zero_mem]⟩
  | 0, _ :: _, hlen, _, _, _, _ => by simp at hlen
  | _ + 1, [⟨b₁, s₁, y₁⟩], _, _, hfalse, hfirst, hb3 => by
    have hb₁ : b₁ = false := hfalse _ List.mem_cons_self
    subst hb₁
    have hs₁ : s₁ = s := hfirst (false, s₁, y₁) rfl
    subst hs₁
    have hstep : DihedralStepB3 (false, s₁) (true, s₁.opp) := (List.isChain_cons_cons.mp hb3).1
    rw [dihedralStepB3_false_iff] at hstep
    simp [sign_opp_ne_self s₁] at hstep
  | m + 1, ⟨b₁, s₁, y₁⟩ :: ⟨b₂, s₂, y₂⟩ :: Y_rest, hlen, _, hfalse, hfirst, hb3 => by
    have hb₁ : b₁ = false := hfalse _ List.mem_cons_self
    have hb₂ : b₂ = false := hfalse _ (List.mem_cons_of_mem _ List.mem_cons_self)
    subst hb₁ hb₂
    have hs₁ : s₁ = s := hfirst (false, s₁, y₁) rfl
    subst hs₁
    have hstep₁ : DihedralStepB3 (false, s₁) (false, s₂) := (List.isChain_cons_cons.mp hb3).1
    rw [dihedralStepB3_false_iff] at hstep₁
    simp only [Bool.false_eq_true, false_and, or_false, true_and] at hstep₁
    subst hstep₁
    have hfalse' : ∀ l ∈ Y_rest, l.1 = false :=
      fun l hl ↦ hfalse l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))
    have hY0' : hCount Y_rest = 0 := by
      rw [hCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro l hl; simp [hfalse' l hl]
    have hfirst' : ∀ l ∈ Y_rest.head?, l.2.1 = s₁ := by
      cases Y_rest with
      | nil => simp
      | cons l₃ _ =>
        intro l hl
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hl
        subst hl
        rcases l₃ with ⟨b₃, s₃, y₃⟩
        have hb₃ : b₃ = false := hfalse' _ List.mem_cons_self
        subst hb₃
        have hstep₂ : DihedralStepB3 (false, s₁.opp) (false, s₃) :=
          (List.isChain_cons_cons.mp hb3.tail).1
        rw [dihedralStepB3_false_iff] at hstep₂
        simpa [DihedralSign.opp_opp] using hstep₂
    obtain ⟨Y', hY'0, hrec⟩ := hop_he_left_of_no_h ω s₁ x₂ m Y_rest (by simp at hlen; omega)
      hY0' hfalse' hfirst' hb3.tail.tail
    refine ⟨(false, s₁.opp, y₂) :: (false, s₁, y₁) :: Y', by simpa [hCount] using hY'0, ?_⟩
    have h1 := offWord_congr_mem [(false, s₁, y₁), (false, s₁.opp, y₂)]
      (Y_rest ++ [(true, s₁.opp, x₂)]) ((true, s₁.opp, x₂) :: Y') [] hrec
    simp only [List.append_nil] at h1
    have hid8 := dihedral_id8_mem ω s₁ y₁ x₂
      (dihedralE_mem_freeLieGSubalgebra n ω (s₁.opp.toZMod n) y₂)
    have h2 := (FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_right _
      (dihedralOffWordPoly n ω Y') hid8
    have h2' : dihedralOffWordPoly n ω ([(false, s₁, y₁), (false, s₁.opp, y₂)] ++
          (true, s₁.opp, x₂) :: Y') -
        dihedralOffWordPoly n ω
          ((true, s₁.opp, x₂) :: (false, s₁.opp, y₂) :: (false, s₁, y₁) :: Y') ∈
        FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
      simpa only [List.cons_append, List.nil_append, dihedralOffWordPoly_cons,
        dihedralOffLetterPoly_mk, dihedralSignedOp_false, dihedralSignedOp_true, sub_mul,
        mul_assoc] using h2
    have hsum := (FreeAlgebra.weakGTIdealSpan ℂ _).add_mem h1 h2'
    simpa [List.cons_append, sub_add_sub_cancel] using hsum

private lemma isChain_drop {α : Type*} {R : α → α → Prop} :
    ∀ (k : ℕ) {l : List α}, l.IsChain R → (l.drop k).IsChain R
  | 0, _, h => h
  | _ + 1, [], _ => .nil
  | k + 1, _ :: _, h => isChain_drop k h.tail

private lemma isChain_take {α : Type*} {R : α → α → Prop} :
    ∀ (k : ℕ) {l : List α}, l.IsChain R → (l.take k).IsChain R
  | 0, _, _ => .nil
  | _ + 1, [], _ => .nil
  | _ + 1, x :: [], _ => by simp
  | k + 1, x :: y :: _, h =>
    match k with
    | 0 => List.isChain_singleton _
    | k' + 1 => .cons_cons (List.isChain_cons_cons.mp h).1 (isChain_take (k' + 1) h.tail)

private lemma offWord_mem_validOffSpan {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (w : List DihedralOffLetter) :
    dihedralOffWordPoly n ω w ∈ validOffSpan n ω := by
  suffices ∀ k (w : List DihedralOffLetter), hCount w ≤ k →
      dihedralOffWordPoly n ω w ∈ validOffSpan n ω from this (hCount w) w le_rfl
  intro k
  induction k with
  | zero =>
    intro w hk
    have hno_true : ∀ l ∈ w, l.1 = true → l.2.1 = .pos := by
      intro l hl ht
      have h0 : hCount w = 0 := Nat.eq_zero_of_le_zero hk
      rw [hCount, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
      exact absurd ht (h0 l hl)
    exact allTrue_mem_validOffSpan hn hω .pos (invB2 .pos w) w hno_true rfl
  | succ k ih =>
    intro w hk
    rcases Nat.lt_or_eq_of_le hk with hlt | hkeq
    · exact ih w (Nat.lt_succ_iff.mp hlt)
    · by_cases hb3 : SkelB3 (offSkel w)
      · by_cases hb1 : SkelB1 (offSkel w)
        · have hex_true : ∃ l ∈ w, l.1 = true := by
            have hne : w.filter (fun l ↦ l.1) ≠ [] :=
              List.ne_nil_of_length_pos (by rw [← hCount, hkeq]; omega)
            obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
            exact ⟨l, (List.mem_filter.mp hl).1, (List.mem_filter.mp hl).2⟩
          obtain ⟨l₀, hl₀, ht₀⟩ := hex_true
          have hall : ∀ l ∈ w, l.1 = true → l.2.1 = l₀.2.1 := fun l hl ht ↦
            hb1 (l.1, l.2.1) (List.mem_map_of_mem hl) (l₀.1, l₀.2.1) (List.mem_map_of_mem hl₀)
              ht ht₀
          exact allTrue_mem_validOffSpan hn hω l₀.2.1 (invB2 l₀.2.1 w) w hall rfl
        · obtain ⟨pre, s, x₁, Y, x₂, post, rfl, hY0⟩ := exists_opp_true_pair_of_not_skelB1 hb1
          have hfalse : ∀ l ∈ Y, l.1 = false := by
            rw [hCount, List.length_eq_zero_iff, List.filter_eq_nil_iff] at hY0
            intro l hl; simpa using hY0 l hl
          let mid := (true, s, x₁) :: (Y ++ [(true, s.opp, x₂)])
          have hb3_mid : SkelB3 (offSkel mid) := by
            have hdrop : (offSkel mid ++ offSkel post).IsChain DihedralStepB3 := by
              have h1 := isChain_drop (offSkel pre).length hb3
              simpa [offSkel, mid, List.append_assoc] using h1
            have htake := isChain_take (offSkel mid).length hdrop
            rw [List.take_left] at htake
            exact htake
          have hfirst : ∀ l ∈ Y.head?, l.2.1 = s := by
            cases Y with
            | nil => simp
            | cons l₁ _ =>
              intro l hl
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hl
              subst hl
              rcases l₁ with ⟨b₁, s₁, y₁⟩
              have hstep : DihedralStepB3 (true, s) (b₁, s₁) :=
                (List.isChain_cons_cons.mp hb3_mid).1
              rw [dihedralStepB3_true_iff] at hstep
              exact hstep.2
          obtain ⟨Y', hY'0, hYhop⟩ := hop_he_left_of_no_h ω s x₂ Y.length Y le_rfl hY0 hfalse
            hfirst hb3_mid.tail
          have hstep1 := offWord_congr_mem (pre ++ [(true, s, x₁)])
            (Y ++ [(true, s.opp, x₂)]) ((true, s.opp, x₂) :: Y') post hYhop
          have hid9_neg : dihedralOffWordPoly n ω [(true, s, x₁), (true, s.opp, x₂)] -
              dihedralOffWordPoly n ω [(false, s.opp, x₂), (false, s, x₁)] ∈
              FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
            have h9 := (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).neg_mem
              (dihedral_id9_mem (n := n) ω s.opp x₂ x₁)
            simpa only [dihedralOffWordPoly_cons, dihedralOffWordPoly_nil, mul_one,
              dihedralOffLetterPoly_mk, dihedralSignedOp_true, dihedralSignedOp_false,
              DihedralSign.opp_opp, neg_sub] using h9
          have hstep2 := offWord_congr_mem pre [(true, s, x₁), (true, s.opp, x₂)]
            [(false, s.opp, x₂), (false, s, x₁)] (Y' ++ post) hid9_neg
          have hstep1' : dihedralOffWordPoly n ω
                (pre ++ [(true, s, x₁)] ++ Y ++ [(true, s.opp, x₂)] ++ post) -
              dihedralOffWordPoly n ω
                (pre ++ [(true, s, x₁), (true, s.opp, x₂)] ++ (Y' ++ post)) ∈
              FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
            simpa [List.append_assoc] using hstep1
          have hk' : hCount (pre ++ [(false, s.opp, x₂), (false, s, x₁)] ++ (Y' ++ post)) ≤ k := by
            simp only [hCount, List.filter_append, List.length_append] at hkeq hY0 hY'0 ⊢
            simp at hkeq ⊢; omega
          exact mem_sup_of_sub_mem hstep1' (mem_sup_of_sub_mem hstep2 (ih _ hk'))
      · obtain ⟨pre, l₁, l₂, post, rfl, hbad⟩ := exists_bad_step_of_not_skelB3 hb3
        by_cases hHH : l₁.1 = true ∧ l₂.1 = true ∧ l₂.2.1 = l₁.2.1.opp
        · rcases l₁ with ⟨b₁, s₁, x₁⟩; rcases l₂ with ⟨b₂, s₂, x₂⟩
          rcases hHH with ⟨rfl, rfl, rfl⟩
          have hid9_neg : dihedralOffWordPoly n ω [(true, s₁, x₁), (true, s₁.opp, x₂)] -
              dihedralOffWordPoly n ω [(false, s₁.opp, x₂), (false, s₁, x₁)] ∈
              FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
            have h9 := (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).neg_mem
              (dihedral_id9_mem (n := n) ω s₁.opp x₂ x₁)
            simpa only [dihedralOffWordPoly_cons, dihedralOffWordPoly_nil, mul_one,
              dihedralOffLetterPoly_mk, dihedralSignedOp_true, dihedralSignedOp_false,
              DihedralSign.opp_opp, neg_sub] using h9
          have hcongr := offWord_congr_mem pre [(true, s₁, x₁), (true, s₁.opp, x₂)]
            [(false, s₁.opp, x₂), (false, s₁, x₁)] post hid9_neg
          have hk' : hCount (pre ++ [(false, s₁.opp, x₂), (false, s₁, x₁)] ++ post) ≤ k := by
            simp only [hCount, List.filter_append, List.length_append] at hkeq ⊢
            simp at hkeq ⊢; omega
          exact mem_sup_of_sub_mem hcongr (ih _ hk')
        · have hz := dihedral_zero_step_mem (n := n) ω l₁ l₂ hbad hHH
          have hm1 := (FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_left
            (dihedralOffWordPoly n ω pre) _ hz
          have hm2 := (FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_right _
            (dihedralOffWordPoly n ω post) hm1
          refine Submodule.mem_sup_left (mem_idealSubmod_iff.mpr ?_)
          simpa [dihedralOffWordPoly_append, mul_assoc] using hm2

private lemma evenWord_perm_congr {n : ℕ} (ω : ℂ) {xs₁ xs₂ : List ℕ} (hp : xs₁.Perm xs₂) :
    dihedralEvenWordPoly n ω xs₁ - dihedralEvenWordPoly n ω xs₂ ∈
      FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
  induction hp with
  | nil => rw [sub_self]; exact (FreeAlgebra.weakGTIdealSpan ℂ _).zero_mem
  | cons x _ ih =>
    have hm := (FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_left (dihedralE n ω 0 x) _ ih
    simpa [mul_sub] using hm
  | swap x y l =>
    have hm := (FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_right _
      (dihedralEvenWordPoly n ω l) (dihedral_id4_mem ω y x)
    simpa [sub_mul, mul_assoc] using hm
  | trans _ _ ih₁ ih₂ =>
    simpa [sub_add_sub_cancel] using (FreeAlgebra.weakGTIdealSpan ℂ _).add_mem ih₁ ih₂

private lemma offLetter_comm_evenWord {n : ℕ} (ω : ℂ) (l : DihedralOffLetter) :
    ∀ evens : List ℕ,
      dihedralOffLetterPoly n ω l * dihedralEvenWordPoly n ω evens -
        ((-1 : ℂ) ^ evens.length) •
          (dihedralEvenWordPoly n ω evens * dihedralOffLetterPoly n ω l) ∈
        FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)
  | [] => by simp [(FreeAlgebra.weakGTIdealSpan ℂ _).zero_mem]
  | x :: xs => by
    have h1 := (FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_right _
      (dihedralEvenWordPoly n ω xs) (dihedral_id2_mem ω x l)
    have h2 := (FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_left
      (dihedralE n ω 0 x) _ (offLetter_comm_evenWord ω l xs)
    have hdiff := (FreeAlgebra.weakGTIdealSpan ℂ _).sub_mem h1 h2
    have heq : (dihedralE n ω 0 x * dihedralOffLetterPoly n ω l +
          dihedralOffLetterPoly n ω l * dihedralE n ω 0 x) * dihedralEvenWordPoly n ω xs -
        dihedralE n ω 0 x * (dihedralOffLetterPoly n ω l * dihedralEvenWordPoly n ω xs -
          (-1 : ℂ) ^ xs.length • (dihedralEvenWordPoly n ω xs * dihedralOffLetterPoly n ω l)) =
        dihedralOffLetterPoly n ω l * (dihedralE n ω 0 x * dihedralEvenWordPoly n ω xs) -
          ((-1 : ℂ) ^ (xs.length + 1)) •
            ((dihedralE n ω 0 x * dihedralEvenWordPoly n ω xs) * dihedralOffLetterPoly n ω l) := by
      simp only [pow_succ, mul_neg_one, neg_smul, mul_sub, add_mul, mul_smul_comm, mul_assoc]
      abel
    simpa [dihedralEvenWordPoly_cons] using heq ▸ hdiff

private noncomputable def normalModIdeal (n : ℕ) (ω : ℂ) :
    Submodule ℂ (FreeAlgebra ℂ (ℕ × DihedralGroup n)) :=
  idealSubmod n ω ⊔ Submodule.span ℂ (dihedralNormalBasis n ω)

private lemma mul_e0_mem_normalModIdeal {n : ℕ} (ω : ℂ) (x : ℕ)
    {f : FreeAlgebra ℂ (ℕ × DihedralGroup n)} (hf : f ∈ normalModIdeal n ω) :
    dihedralE n ω 0 x * f ∈ normalModIdeal n ω := by
  rcases Submodule.mem_sup.mp hf with ⟨u, hu, v, hv, rfl⟩
  clear hf
  rw [mul_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (mem_idealSubmod_iff.mpr
    ((FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_left _ _ (mem_idealSubmod_iff.mp hu)))) ?_
  induction hv using Submodule.span_induction with
  | mem _ hb =>
    rcases hb with ⟨m, rfl⟩
    let evens' := (x :: m.evens).insertionSort (· ≤ ·)
    let m' : DihedralNormalMonomial :=
      ⟨evens', m.offs, List.pairwise_insertionSort (· ≤ ·) (x :: m.evens), m.offs_valid⟩
    have hperm := evenWord_perm_congr (n := n) ω
      (List.perm_insertionSort (· ≤ ·) (x :: m.evens)).symm
    have hcongr : dihedralE n ω 0 x * m.toPoly n ω - m'.toPoly n ω ∈
        FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
      have hm := (FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_right _
        (dihedralOffWordPoly n ω m.offs) hperm
      have hsub : dihedralE n ω 0 x * (dihedralEvenWordPoly n ω m.evens *
            dihedralOffWordPoly n ω m.offs) -
          dihedralEvenWordPoly n ω evens' * dihedralOffWordPoly n ω m.offs =
          (dihedralEvenWordPoly n ω (x :: m.evens) - dihedralEvenWordPoly n ω evens') *
            dihedralOffWordPoly n ω m.offs := by
        simp [dihedralEvenWordPoly_cons, sub_mul, mul_assoc]
      rw [DihedralNormalMonomial.toPoly_def, DihedralNormalMonomial.toPoly_def, hsub]
      exact hm
    exact mem_sup_of_sub_mem hcongr (Submodule.mem_sup_right (Submodule.subset_span ⟨m', rfl⟩))
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha

private lemma mul_offLetter_mem_normalModIdeal {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (l : DihedralOffLetter)
    {f : FreeAlgebra ℂ (ℕ × DihedralGroup n)} (hf : f ∈ normalModIdeal n ω) :
    dihedralOffLetterPoly n ω l * f ∈ normalModIdeal n ω := by
  rcases Submodule.mem_sup.mp hf with ⟨u, hu, v, hv, rfl⟩
  clear hf
  rw [mul_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (mem_idealSubmod_iff.mpr
    ((FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_left _ _ (mem_idealSubmod_iff.mp hu)))) ?_
  induction hv using Submodule.span_induction with
  | mem _ hb =>
    rcases hb with ⟨m, rfl⟩
    have hcomm := (FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_right _
      (dihedralOffWordPoly n ω m.offs) (offLetter_comm_evenWord ω l m.evens)
    have hcomm' : dihedralOffLetterPoly n ω l * m.toPoly n ω -
        ((-1 : ℂ) ^ m.evens.length) •
          (dihedralEvenWordPoly n ω m.evens * dihedralOffWordPoly n ω (l :: m.offs)) ∈
        FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
      simpa [DihedralNormalMonomial.toPoly_def, sub_mul, smul_mul_assoc, mul_assoc] using hcomm
    refine mem_sup_of_sub_mem hcomm' (Submodule.smul_mem _ _ ?_)
    rcases Submodule.mem_sup.mp (offWord_mem_validOffSpan hn hω (l :: m.offs)) with
      ⟨u₀, hu₀, v₀, hv₀, hsum₀⟩
    rw [← hsum₀, mul_add]
    clear hsum₀
    refine Submodule.add_mem _ (Submodule.mem_sup_left (mem_idealSubmod_iff.mpr
      ((FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_left _ _ (mem_idealSubmod_iff.mp hu₀)))) ?_
    induction hv₀ using Submodule.span_induction with
    | mem _ hw =>
      rcases hw with ⟨w', hw'_valid, rfl⟩
      exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨⟨m.evens, w', m.evens_sorted, hw'_valid⟩, rfl⟩)
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha

private lemma all_mem_normalModIdeal {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (f : FreeAlgebra ℂ (ℕ × DihedralGroup n)) :
    f ∈ normalModIdeal n ω := by
  have hleft : ∀ g ∈ normalModIdeal n ω, f * g ∈ normalModIdeal n ω := by
    induction f using FreeAlgebra.induction with
    | grade0 r =>
      intro g hg
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ r hg
    | grade1 p =>
      rcases p with ⟨x, d⟩
      intro g hg
      cases d with
      | r m =>
        have hrel := (FreeAlgebra.weakGTIdealSpan ℂ _).neg_mem (dihedral_gen_r_decomp_mem hω x m)
        have hmul := (FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_right _ g hrel
        have hcongr : FreeAlgebra.ι ℂ (x, .r m) * g -
            (dihedralE n ω 0 x * g +
              (((ω⁻¹) ^ (1 : ZMod n).val) ^ (-m).val) •
                (dihedralOffLetterPoly n ω (false, .pos, x) * g) +
              (((ω⁻¹) ^ (-1 : ZMod n).val) ^ (-m).val) •
                (dihedralOffLetterPoly n ω (false, .neg, x) * g)) ∈
            FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
          have heq : -(dihedralE n ω 0 x +
                ((ω⁻¹) ^ (1 : ZMod n).val) ^ (-m).val • dihedralE n ω 1 x +
                ((ω⁻¹) ^ (-1 : ZMod n).val) ^ (-m).val • dihedralE n ω (-1) x -
                FreeAlgebra.ι ℂ (x, .r m)) * g =
              FreeAlgebra.ι ℂ (x, .r m) * g -
              (dihedralE n ω 0 x * g +
                (((ω⁻¹) ^ (1 : ZMod n).val) ^ (-m).val) •
                  (dihedralOffLetterPoly n ω (false, .pos, x) * g) +
                (((ω⁻¹) ^ (-1 : ZMod n).val) ^ (-m).val) •
                  (dihedralOffLetterPoly n ω (false, .neg, x) * g)) := by
            simp only [dihedralOffLetterPoly_mk, dihedralSignedOp_false, DihedralSign.toZMod_pos,
              DihedralSign.toZMod_neg, neg_sub, sub_mul, add_mul, smul_mul_assoc]
          rwa [heq] at hmul
        refine mem_sup_of_sub_mem hcongr ?_
        exact Submodule.add_mem _ (Submodule.add_mem _ (mul_e0_mem_normalModIdeal ω x hg)
          (Submodule.smul_mem _ _ (mul_offLetter_mem_normalModIdeal hn hω _ hg)))
          (Submodule.smul_mem _ _ (mul_offLetter_mem_normalModIdeal hn hω _ hg))
      | sr m =>
        have hrel := (FreeAlgebra.weakGTIdealSpan ℂ _).neg_mem
          (dihedral_gen_sr_decomp_mem hn hω x m)
        have hmul := (FreeAlgebra.weakGTIdealSpan ℂ _).mul_mem_right _ g hrel
        have hcongr : FreeAlgebra.ι ℂ (x, .sr m) * g -
            (-(dihedralE n ω 0 x * g) +
              (((ω⁻¹) ^ (1 : ZMod n).val) ^ m.val) •
                (dihedralOffLetterPoly n ω (true, .neg, x) * g) +
              (((ω⁻¹) ^ (-1 : ZMod n).val) ^ m.val) •
                (dihedralOffLetterPoly n ω (true, .pos, x) * g)) ∈
            FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω) := by
          have heq : -(-dihedralE n ω 0 x +
                ((ω⁻¹) ^ (1 : ZMod n).val) ^ m.val • dihedralHE n ω (-1) x +
                ((ω⁻¹) ^ (-1 : ZMod n).val) ^ m.val • dihedralHE n ω 1 x -
                FreeAlgebra.ι ℂ (x, .sr m)) * g =
              FreeAlgebra.ι ℂ (x, .sr m) * g -
              (-(dihedralE n ω 0 x * g) +
                (((ω⁻¹) ^ (1 : ZMod n).val) ^ m.val) •
                  (dihedralOffLetterPoly n ω (true, .neg, x) * g) +
                (((ω⁻¹) ^ (-1 : ZMod n).val) ^ m.val) •
                  (dihedralOffLetterPoly n ω (true, .pos, x) * g)) := by
            simp only [dihedralOffLetterPoly_mk, dihedralSignedOp_true, DihedralSign.toZMod_pos,
              DihedralSign.toZMod_neg, neg_sub, sub_mul, add_mul, neg_mul, smul_mul_assoc]
          rwa [heq] at hmul
        refine mem_sup_of_sub_mem hcongr ?_
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.neg_mem _ (mul_e0_mem_normalModIdeal ω x hg))
          (Submodule.smul_mem _ _ (mul_offLetter_mem_normalModIdeal hn hω _ hg)))
          (Submodule.smul_mem _ _ (mul_offLetter_mem_normalModIdeal hn hω _ hg))
    | add _ _ ha hb => intro g hg; rw [add_mul]; exact Submodule.add_mem _ (ha g hg) (hb g hg)
    | mul a b ha hb => intro g hg; rw [mul_assoc]; exact ha (b * g) (hb g hg)
  have hone : (1 : FreeAlgebra ℂ (ℕ × DihedralGroup n)) ∈ normalModIdeal n ω := by
    let m0 : DihedralNormalMonomial := ⟨[], [], .nil, isDihedralValidOffWord_nil⟩
    have hm0 : m0.toPoly n ω = 1 := by simp [m0, DihedralNormalMonomial.toPoly_def]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨m0, hm0⟩)
  simpa using hleft 1 hone

/-- **Quotient spanning by normal-form monomials** (`\label{Lema10}`): for $n \ge 3$ and any
primitive $n$-th root of unity $\omega \in \mathbb{C}$, the image of
`dihedralNormalBasis n ω` spans the quotient algebra $\mathbb{C}\langle X; D_n \rangle / I$
modulo the weak $D_n$-ideal generated by `dihedralWeakBasis n ω`. -/
theorem span_quotient_dihedralNormalBasis_eq_top {n : ℕ} [NeZero n] (hn : 3 ≤ n) (ω : ℂ)
    (hω : IsPrimitiveRoot ω n) :
    Submodule.span ℂ
      ((Ideal.Quotient.mkₐ ℂ
        (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).asIdeal) ''
        dihedralNormalBasis n ω) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mkₐ ℂ _ f ∈ _
  rcases Submodule.mem_sup.mp (all_mem_normalModIdeal hn hω f) with ⟨u, hu, v, hv, rfl⟩
  have hu' : u ∈ (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).asIdeal :=
    TwoSidedIdeal.mem_asIdeal.mpr (mem_idealSubmod_iff.mp hu)
  rw [map_add, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hu', zero_add]
  have hmem : (Ideal.Quotient.mkₐ ℂ
        (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).asIdeal) v ∈
      Submodule.map
        (Ideal.Quotient.mkₐ ℂ
          (FreeAlgebra.weakGTIdealSpan ℂ (dihedralWeakBasis n ω)).asIdeal).toLinearMap
        (Submodule.span ℂ (dihedralNormalBasis n ω)) :=
    Submodule.mem_map_of_mem hv
  rw [Submodule.map_span] at hmem
  rw [Ideal.Quotient.mkₐ_eq_mk] at hmem
  convert hmem using 2
  ext y
  simp [Ideal.Quotient.mkₐ_eq_mk]

end QuotientSpanningLemma10

end Papers.arxiv_2402_13986
