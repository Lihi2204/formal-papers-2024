module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Galliano, Ross J. Kang, "Largest
   component in Boolean sublattices", arXiv:2411.07985, https://arxiv.org/abs/2411.07985.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07985.Defs
public import Papers.arxiv_2411_07985.LubellAndSkipless

/-!
# The Case `k = 2` for Even `n`

Formalizes Subsection 3.2 (`condsperner.tex:757-881`) of Galliano and Kang,
*Largest component in Boolean sublattices* (`arXiv:2411.07985`), proving that for even `n`,
every family $\mathcal{F} \subseteq 2^{[n]}$ with component order at most $4$ satisfies
$|\mathcal{F}| \le 4 \binom{n - 2}{n / 2 - 1}$, via pure-$\mathbb{N}$ middle-binomial bounds.

## Main declarations

- `Papers.arxiv_2411_07985.card_meetingPerms_compl`, `card_meetingPerms_singleton`,
  `card_meetingPerms_pair`, `card_meetingPerms_twoFork`, `card_meetingPerms_diamond`,
  `card_meetingPerms_threeFork`, `card_meetingPerms_p4`: complementation invariance and exact
  meeting-permutation counts for nonempty connected skipless shapes of order at most $4$.
- `Papers.arxiv_2411_07985.four_mul_card_meetingPerms_ge_of_skipless`: unified pure-$\mathbb{N}$
  component lower bound $4 |S(C)| \ge |C| \cdot n(n - 1) ((n / 2 - 1)!)^2$.
- `Papers.arxiv_2411_07985.case_two_even`: main theorem (`k = 2`, even `n`).
-/

public section

namespace Papers.arxiv_2411_07985

open Finset

/-! ### 1. Basic `meetSet` and Complementation Tools -/

section MeetSetAndCompl

private def meetSet {n : ℕ} (A : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦ A ∈ Finset.permChain σ

private lemma mem_meetSet_iff {n : ℕ} {A : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ meetSet A ↔ A ∈ Finset.permChain σ := by simp [meetSet]

private lemma card_meetSet {n : ℕ} (A : Finset (Fin n)) :
    (meetSet A).card = A.card.factorial * (n - A.card).factorial :=
  Finset.card_filter_mem_permChain A

private lemma meetingPerms_eq_biUnion {n : ℕ} (S : Finset (Finset (Fin n))) :
    meetingPerms S = S.biUnion meetSet := by
  ext σ; simp [mem_meetingPerms_iff, mem_meetSet_iff]

private lemma disjoint_meetSet_of_incomparable {n : ℕ} {A B : Finset (Fin n)}
    (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) : Disjoint (meetSet A) (meetSet B) := by
  rw [Finset.disjoint_left]; intro σ hA hB; rw [mem_meetSet_iff] at hA hB
  rcases Finset.isChain_permChain σ (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hB)
      (fun h ↦ hAB (h ▸ Finset.Subset.rfl)) with h | h <;> [exact hAB h; exact hBA h]

private lemma disjoint_meetSet_of_card_eq_ne {n : ℕ} {A B : Finset (Fin n)}
    (hcard : A.card = B.card) (hne : A ≠ B) : Disjoint (meetSet A) (meetSet B) :=
  disjoint_meetSet_of_incomparable (fun h ↦ hne (Finset.eq_of_subset_of_card_le h hcard.ge))
    (fun h ↦ hne (Finset.eq_of_subset_of_card_le h hcard.le).symm)

private lemma card_inter_meetSet_of_ssubset_succ {n : ℕ} {A B : Finset (Fin n)}
    (hAB : A ⊂ B) (hcard : B.card = A.card + 1) :
    (meetSet A ∩ meetSet B).card = A.card.factorial * (n - A.card - 1).factorial := by
  have hinter : meetSet A ∩ meetSet B = Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      A ∈ Finset.permChain σ ∧ B ∈ Finset.permChain σ := by ext σ; simp [mem_meetSet_iff]
  rw [hinter, Finset.card_filter_mem_permChain_pair hAB, hcard]; simp [Nat.sub_add_eq]

private lemma card_biUnion_meetSet {n k : ℕ} {S : Finset (Finset (Fin n))}
    (hc : ∀ F ∈ S, F.card = k) :
    (S.biUnion meetSet).card = S.card * (k.factorial * (n - k).factorial) := by
  rw [Finset.card_biUnion fun F hF F' hF' hne ↦
      disjoint_meetSet_of_card_eq_ne ((hc F hF).trans (hc F' hF').symm) hne,
    Finset.sum_congr rfl fun F hF ↦ by rw [card_meetSet, hc F hF],
    Finset.sum_const, smul_eq_mul]

private lemma card_biUnion_meetSet_inter {n k : ℕ} {S : Finset (Finset (Fin n))}
    {G : Finset (Fin n)} (hc : ∀ F ∈ S, F.card = k) (hG : G.card = k + 1)
    (hsub : ∀ F ∈ S, F ⊂ G) :
    ((S.biUnion meetSet) ∩ meetSet G).card = S.card * (k.factorial * (n - k - 1).factorial) := by
  have heq : S.biUnion meetSet ∩ meetSet G = S.biUnion (fun F ↦ meetSet F ∩ meetSet G) := by
    ext σ; simp only [Finset.mem_inter, Finset.mem_biUnion]; tauto
  rw [heq, Finset.card_biUnion fun F hF F' hF' hne ↦
      (disjoint_meetSet_of_card_eq_ne ((hc F hF).trans (hc F' hF').symm) hne).mono
        Finset.inter_subset_left Finset.inter_subset_left,
    Finset.sum_congr rfl fun F hF ↦ by
      rw [card_inter_meetSet_of_ssubset_succ (hsub F hF) (hG.trans (hc F hF ▸ rfl)), hc F hF],
    Finset.sum_const, smul_eq_mul]

private def revPerm (n : ℕ) : Equiv.Perm (Fin n) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

private lemma revPerm_mul_revPerm (n : ℕ) : revPerm n * revPerm n = 1 := by ext i; simp [revPerm]

private lemma permChainSet_mul_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    Finset.permChainSet (σ * revPerm n) (n - k) = (Finset.permChainSet σ k)ᶜ := by
  ext x; simp only [Finset.mem_permChainSet_iff, Finset.mem_compl]
  have hsymm : ((σ * revPerm n).symm x).val = n - 1 - (σ.symm x).val := by
    change (Fin.rev (σ.symm x)).val = n - 1 - (σ.symm x).val; rw [Fin.val_rev]; omega
  rw [hsymm]; have hlt : (σ.symm x).val < n := (σ.symm x).isLt; omega

private lemma mem_permChain_mul_revPerm_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} :
    Aᶜ ∈ Finset.permChain (σ * revPerm n) ↔ A ∈ Finset.permChain σ := by
  have ha : A.card ≤ n := by simpa using A.card_le_univ
  rw [Finset.mem_permChain_iff, Finset.mem_permChain_iff, Finset.card_compl, Fintype.card_fin,
    permChainSet_mul_revPerm σ ha]; exact compl_injective.eq_iff

/-- Complementation preserves the number of meeting permutations of a set family. -/
theorem card_meetingPerms_compl {n : ℕ} (C : Finset (Finset (Fin n))) :
    (meetingPerms (C.image compl)).card = (meetingPerms C).card := by
  refine Finset.card_bij (fun σ _ ↦ σ * revPerm n) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
  · intro σ hσ; obtain ⟨B, hB, hch⟩ := mem_meetingPerms_iff.mp hσ
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB; refine mem_meetingPerms_iff.mpr ⟨A, hA, ?_⟩
    rw [← mem_permChain_mul_revPerm_iff]; simpa [mul_assoc, revPerm_mul_revPerm] using hch
  · intro σ hσ; obtain ⟨A, hA, hch⟩ := mem_meetingPerms_iff.mp hσ
    refine ⟨σ * revPerm n, mem_meetingPerms_iff.mpr ⟨Aᶜ, Finset.mem_image_of_mem compl hA,
      mem_permChain_mul_revPerm_iff.mpr hch⟩, by simp [mul_assoc, revPerm_mul_revPerm]⟩

end MeetSetAndCompl

/-! ### 2. Exact Meeting Counts for Component Shapes of Order at Most 4 -/

section ExactShapeCounts

private lemma card_meetingPerms_star {n k : ℕ} {S : Finset (Finset (Fin n))}
    {G : Finset (Fin n)} (hSne : S.Nonempty) (hSn : S.card ≤ n + 1)
    (hc : ∀ F ∈ S, F.card = k) (hG : G.card = k + 1) (hsub : ∀ F ∈ S, F ⊂ G) :
    (meetingPerms (insert G S)).card =
      (S.card - 1) * k.factorial * (n - k).factorial +
        k.factorial * (n - k - 1).factorial * (n + 1 - S.card) := by
  have hb : G.card ≤ n := by simpa using G.card_le_univ
  let r := n - k - 1
  have hunion : meetingPerms (insert G S) = S.biUnion meetSet ∪ meetSet G := by
    rw [meetingPerms_eq_biUnion, Finset.biUnion_insert, Finset.union_comm]
  have hid := Finset.card_union_add_card_inter (S.biUnion meetSet) (meetSet G)
  rw [← hunion, card_biUnion_meetSet hc, card_biUnion_meetSet_inter hc hG hsub, card_meetSet,
    hG, show n - k - 1 = r by omega, show n - k = r + 1 by omega,
    show n - (k + 1) = r by omega] at hid
  rw [show n - k - 1 = r by omega, show n - k = r + 1 by omega]
  refine Nat.add_right_cancel (hid.trans ?_)
  rw [Nat.factorial_succ r, Nat.factorial_succ k]; zify [hSne.card_pos, hSn]
  rw [show (n : ℤ) + 1 = r + k + 2 by exact_mod_cast (by omega : n + 1 = r + k + 2)]; ring

/-- Exact meeting-permutation count for a singleton component `{F}` (`condsperner.tex:778`). -/
theorem card_meetingPerms_singleton {n : ℕ} (F : Finset (Fin n)) :
    (meetingPerms ({F} : Finset (Finset (Fin n)))).card =
      F.card.factorial * (n - F.card).factorial := by
  rw [meetingPerms_eq_biUnion, Finset.singleton_biUnion, card_meetSet]

/-- Exact meeting-permutation count for a 2-chain `{F₁, F₂}` with `F₁ ⊂ F₂` and
`|F₂| = |F₁| + 1` (`condsperner.tex:782-785`). -/
theorem card_meetingPerms_pair {n : ℕ} {F₁ F₂ : Finset (Fin n)} (hsub : F₁ ⊂ F₂)
    (hcard : F₂.card = F₁.card + 1) :
    (meetingPerms ({F₁, F₂} : Finset (Finset (Fin n)))).card =
      n * F₁.card.factorial * (n - F₁.card - 1).factorial := by
  have hb : F₂.card ≤ n := by simpa using F₂.card_le_univ
  have hst := card_meetingPerms_star (S := {F₁}) (G := F₂) (Finset.singleton_nonempty F₁)
    (by simp) (by simp) hcard (by simp [hsub])
  rw [Finset.pair_comm F₁ F₂, hst]
  simp only [Finset.card_singleton, Nat.sub_self, zero_mul, zero_add, Nat.add_sub_cancel]; ring

private lemma ge_two_of_two_distinct_subsets {n : ℕ} {F₁ F₂ G : Finset (Fin n)}
    (hne : F₁ ≠ F₂) (hc : F₁.card = F₂.card) (hG : G.card = F₁.card + 1) : 2 ≤ n := by
  have hkpos : 1 ≤ F₁.card := by
    by_contra h0; have hz : F₁.card = 0 := by omega
    exact hne ((Finset.card_eq_zero.mp hz).trans (Finset.card_eq_zero.mp (hc.symm.trans hz)).symm)
  have hb : G.card ≤ n := by simpa using G.card_le_univ
  omega

/-- Exact meeting-permutation count for a 2-fork `{F₁, F₂, F₃}` with `F₁ ≠ F₂`,
`|F₁| = |F₂| = k`, and `F₁, F₂ ⊂ F₃` on layer `k + 1` (`condsperner.tex:802-806`). -/
theorem card_meetingPerms_twoFork {n : ℕ} {F₁ F₂ F₃ : Finset (Fin n)} (hne : F₁ ≠ F₂)
    (hc₁ : F₁.card = F₂.card) (h₁ : F₁ ⊂ F₃) (h₂ : F₂ ⊂ F₃) (hcard : F₃.card = F₁.card + 1) :
    (meetingPerms ({F₁, F₂, F₃} : Finset (Finset (Fin n)))).card =
      F₁.card.factorial * (n - F₁.card).factorial +
        F₁.card.factorial * (n - F₁.card - 1).factorial * (n - 1) := by
  have hn2 := ge_two_of_two_distinct_subsets hne hc₁ hcard
  have hS2 : ({F₁, F₂} : Finset (Finset (Fin n))).card = 2 := Finset.card_pair hne
  have heq : ({F₁, F₂, F₃} : Finset (Finset (Fin n))) = insert F₃ {F₁, F₂} := by
    ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [heq, card_meetingPerms_star ⟨F₁, Finset.mem_insert_self _ _⟩ (by omega)
      (by simp [← hc₁]) hcard (by simp [h₁, h₂]),
    hS2, show (2 : ℕ) - 1 = 1 by decide, one_mul, show n + 1 - 2 = n - 1 by omega]

/-- Exact meeting-permutation count for a 3-fork `{F₁, F₂, F₃, F₄}` with `F₁, F₂, F₃` distinct
on layer `k` and contained in `F₄` on layer `k + 1` (`condsperner.tex:839-844`). -/
theorem card_meetingPerms_threeFork {n : ℕ} {F₁ F₂ F₃ F₄ : Finset (Fin n)}
    (hne₁₂ : F₁ ≠ F₂) (hne₁₃ : F₁ ≠ F₃) (hne₂₃ : F₂ ≠ F₃) (hc₁₂ : F₁.card = F₂.card)
    (hc₁₃ : F₁.card = F₃.card) (h₁ : F₁ ⊂ F₄) (h₂ : F₂ ⊂ F₄) (h₃ : F₃ ⊂ F₄)
    (hcard : F₄.card = F₁.card + 1) :
    (meetingPerms ({F₁, F₂, F₃, F₄} : Finset (Finset (Fin n)))).card =
      2 * F₁.card.factorial * (n - F₁.card).factorial +
        F₁.card.factorial * (n - F₁.card - 1).factorial * (n - 2) := by
  have hn2 := ge_two_of_two_distinct_subsets hne₁₂ hc₁₂ hcard
  have hS3 : ({F₁, F₂, F₃} : Finset (Finset (Fin n))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne₁₂, hne₁₃]), Finset.card_pair hne₂₃]
  have heq : ({F₁, F₂, F₃, F₄} : Finset (Finset (Fin n))) = insert F₄ {F₁, F₂, F₃} := by
    ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [heq, card_meetingPerms_star ⟨F₁, Finset.mem_insert_self _ _⟩ (by omega)
      (by simp [← hc₁₂, ← hc₁₃]) hcard (by simp [h₁, h₂, h₃]),
    hS3, show (3 : ℕ) - 1 = 2 by decide, show n + 1 - 3 = n - 2 by omega]

private lemma card_diamondInterval {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    (diamondInterval A B).card = 2 ^ (B.card - A.card) := by
  rw [show (diamondInterval A B).card = (B \ A).powerset.card from Finset.card_bij (fun X _ ↦ X \ A)
    (fun _ hX ↦ Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff (mem_diamondInterval_iff.mp hX).2 Finset.Subset.rfl))
    (fun _ h₁ _ h₂ e ↦ by rw [← Finset.sdiff_union_of_subset (mem_diamondInterval_iff.mp h₁).1,
      e, Finset.sdiff_union_of_subset (mem_diamondInterval_iff.mp h₂).1])
    (fun S hS ↦ ⟨S ∪ A, mem_diamondInterval_iff.mpr ⟨Finset.subset_union_right,
      Finset.union_subset ((Finset.mem_powerset.mp hS).trans Finset.sdiff_subset) hAB⟩, by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hz, hzn⟩ ↦ hz.resolve_right hzn,
        fun hz ↦ ⟨Or.inl hz, (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS hz)).2⟩⟩⟩),
    Finset.card_powerset, Finset.card_sdiff_of_subset hAB]

private lemma card_diamond_union_inter {α : Type*} [DecidableEq α] {SA SB S₁ S₂ : Finset α}
    (hdisj : Disjoint S₁ S₂) (hsub : SA ∩ SB ⊆ S₁ ∪ S₂) :
    (SA ∪ SB ∪ (S₁ ∪ S₂)).card +
      ((SA ∩ S₁).card + (SB ∩ S₁).card + (SA ∩ S₂).card + (SB ∩ S₂).card) =
      SA.card + SB.card + S₁.card + S₂.card := by
  have h1 := Finset.card_union_add_card_inter (SA ∪ SB) (S₁ ∪ S₂)
  have h2 := Finset.card_union_add_card_inter SA SB
  have h3 := Finset.card_union_of_disjoint hdisj
  have h5 : ((SA ∪ SB) ∩ (S₁ ∪ S₂)).card = ((SA ∪ SB) ∩ S₁).card + ((SA ∪ SB) ∩ S₂).card := by
    rw [Finset.inter_union_distrib_left]
    exact Finset.card_union_of_disjoint
      (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)
  have h6 : ∀ S : Finset α,
      ((SA ∪ SB) ∩ S).card + (SA ∩ SB ∩ S).card = (SA ∩ S).card + (SB ∩ S).card := fun S ↦ by
    have heq : (SA ∩ S) ∩ (SB ∩ S) = SA ∩ SB ∩ S := by ext z; simp only [Finset.mem_inter]; tauto
    rw [Finset.union_inter_distrib_right, ← heq]; exact Finset.card_union_add_card_inter _ _
  have h8 : (SA ∩ SB).card = (SA ∩ SB ∩ S₁).card + (SA ∩ SB ∩ S₂).card := by
    have heq : SA ∩ SB = (SA ∩ SB ∩ S₁) ∪ (SA ∩ SB ∩ S₂) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
    conv_lhs => rw [heq]
    exact Finset.card_union_of_disjoint
      (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)
  have h61 := h6 S₁; have h62 := h6 S₂; omega

/-- Exact meeting-permutation count for a 4-element diamond `diamondInterval A B` with
`A ⊆ B` and `|B| = |A| + 2` (`condsperner.tex:692,837`). -/
theorem card_meetingPerms_diamond {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (hcard : B.card = A.card + 2) :
    (meetingPerms (diamondInterval A B)).card =
      n * (n - 1) * A.card.factorial * (n - A.card - 2).factorial := by
  have hb : B.card ≤ n := by simpa using B.card_le_univ
  obtain ⟨x, y, hxy, hBA⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_sdiff_of_subset hAB, hcard]; omega : (B \ A).card = 2)
  obtain ⟨hxB, hxA⟩ := Finset.mem_sdiff.mp (hBA ▸ Finset.mem_insert_self _ _)
  obtain ⟨hyB, hyA⟩ := Finset.mem_sdiff.mp
    (hBA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let X₁ := insert x A; let X₂ := insert y A
  have hX₁c : X₁.card = A.card + 1 := Finset.card_insert_of_notMem hxA
  have hX₂c : X₂.card = A.card + 1 := Finset.card_insert_of_notMem hyA
  have hX₁₂ : X₁ ≠ X₂ := fun heq ↦
    (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self x A : x ∈ X₂)).elim hxy hxA
  have hlt : ∀ {U V : Finset (Fin n)}, U ⊆ V → U.card < V.card → U ⊂ V := fun hUV hc ↦
    lt_of_le_of_ne hUV fun h ↦ by subst h; omega
  have hAX₁ : A ⊂ X₁ := Finset.ssubset_insert hxA; have hAX₂ : A ⊂ X₂ := Finset.ssubset_insert hyA
  have hX₁B : X₁ ⊂ B := hlt (Finset.insert_subset_iff.mpr ⟨hxB, hAB⟩) (by omega)
  have hX₂B : X₂ ⊂ B := hlt (Finset.insert_subset_iff.mpr ⟨hyB, hAB⟩) (by omega)
  have hne_c : ∀ {U V : Finset (Fin n)}, U.card ≠ V.card → U ≠ V := fun h h' ↦ h (congrArg _ h')
  have hdiam_eq : diamondInterval A B = {A, X₁, X₂, B} := by
    refine (Finset.eq_of_subset_of_card_le (fun W hW ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hW
      rcases hW with rfl | rfl | rfl | rfl <;> exact mem_diamondInterval_iff.mpr (by
        first | exact ⟨Finset.Subset.rfl, hAB⟩ | exact ⟨hAX₁.le, hX₁B.le⟩ |
          exact ⟨hAX₂.le, hX₂B.le⟩ | exact ⟨hAB, Finset.Subset.rfl⟩)
    · rw [card_diamondInterval hAB, hcard, Nat.add_sub_cancel_left,
        Finset.card_insert_of_notMem (by simp [hne_c (by omega : A.card ≠ X₁.card),
          hne_c (by omega : A.card ≠ X₂.card), hne_c (by omega : A.card ≠ B.card)]),
        Finset.card_insert_of_notMem (by simp [hX₁₂, hne_c (by omega : X₁.card ≠ B.card)]),
        Finset.card_pair (hne_c (by omega : X₂.card ≠ B.card))]; decide
  have hAB_sub : meetSet A ∩ meetSet B ⊆ meetSet X₁ ∪ meetSet X₂ := by
    intro σ hσ; obtain ⟨hσA, hσB⟩ := Finset.mem_inter.mp hσ
    rw [mem_meetSet_iff, Finset.mem_permChain_iff] at hσA hσB
    let M := Finset.permChainSet σ (A.card + 1)
    have hM_card : M.card = A.card + 1 := Finset.card_permChainSet σ (by omega)
    have hM_diam : M ∈ ({A, X₁, X₂, B} : Finset (Finset (Fin n))) :=
      hdiam_eq ▸ mem_diamondInterval_iff.mpr ⟨hσA ▸ Finset.permChainSet_mono σ (Nat.le_succ _),
        hσB ▸ Finset.permChainSet_mono σ (by omega)⟩
    have hM_ch : M ∈ Finset.permChain σ := Finset.mem_permChain_iff.mpr (by rw [hM_card])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM_diam
    rcases hM_diam with h | h | h | h <;>
      [exfalso; exact Finset.mem_union_left _ (mem_meetSet_iff.mpr (h ▸ hM_ch));
       exact Finset.mem_union_right _ (mem_meetSet_iff.mpr (h ▸ hM_ch)); exfalso] <;>
      have := congrArg Finset.card h <;> omega
  have hsum := card_diamond_union_inter
    (disjoint_meetSet_of_card_eq_ne (hX₁c.trans hX₂c.symm) hX₁₂) hAB_sub
  have hmeet_eq : meetingPerms (diamondInterval A B) =
      meetSet A ∪ meetSet B ∪ (meetSet X₁ ∪ meetSet X₂) := by
    rw [hdiam_eq, meetingPerms_eq_biUnion, Finset.biUnion_insert, Finset.biUnion_insert,
      Finset.biUnion_insert, Finset.singleton_biUnion]; ac_rfl
  let k := A.card; let r := n - k - 2
  rw [← hmeet_eq, Finset.inter_comm (meetSet B) (meetSet X₁),
    Finset.inter_comm (meetSet B) (meetSet X₂), card_inter_meetSet_of_ssubset_succ hAX₁ hX₁c,
    card_inter_meetSet_of_ssubset_succ hX₁B (by omega),
    card_inter_meetSet_of_ssubset_succ hAX₂ hX₂c,
    card_inter_meetSet_of_ssubset_succ hX₂B (by omega), card_meetSet, card_meetSet, card_meetSet,
    card_meetSet, hX₁c, hX₂c, hcard, show n - A.card - 1 = r + 1 by omega,
    show n - (A.card + 1) - 1 = r by omega, show n - A.card = r + 2 by omega,
    show n - (A.card + 2) = r by omega, show n - (A.card + 1) = r + 1 by omega] at hsum
  rw [show n - A.card - 2 = r by omega]; refine Nat.add_right_cancel (hsum.trans ?_)
  rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k, Nat.factorial_succ (r + 1),
    Nat.factorial_succ r]; zify [show 1 ≤ n by omega]
  rw [show (n : ℤ) = k + r + 2 by exact_mod_cast (by omega : n = k + r + 2)]; ring

/-- Exact meeting-permutation count for a `P₄` component `{F₁, F₂, F₃, F₄}` with
`|F₁| = |F₂| = k`, `|F₃| = |F₄| = k + 1`, `F₁ ⊂ F₃`, `F₂ ⊂ F₃`, `F₂ ⊂ F₄`, and
`¬ F₁ ⊆ F₄` (`condsperner.tex:848-852`). -/
theorem card_meetingPerms_p4 {n : ℕ} {F₁ F₂ F₃ F₄ : Finset (Fin n)}
    (hne₁₂ : F₁ ≠ F₂) (hc₁₂ : F₁.card = F₂.card) (hc₃₄ : F₃.card = F₄.card)
    (h₁₃ : F₁ ⊂ F₃) (h₂₃ : F₂ ⊂ F₃) (h₂₄ : F₂ ⊂ F₄) (hn₁₄ : ¬ F₁ ⊆ F₄)
    (hcard : F₃.card = F₁.card + 1) :
    (meetingPerms ({F₁, F₂, F₃, F₄} : Finset (Finset (Fin n)))).card =
      F₁.card.factorial * (n - F₁.card - 1).factorial * (2 * n - 1) := by
  have hn2 := ge_two_of_two_distinct_subsets hne₁₂ hc₁₂ hcard
  have hne₃₄ : F₃ ≠ F₄ := fun h ↦ hn₁₄ (h ▸ h₁₃.le)
  have hb : F₃.card ≤ n := by simpa using F₃.card_le_univ
  let k := F₁.card; let r := n - k - 1
  let U := meetSet F₁ ∪ meetSet F₂; let V := meetSet F₃ ∪ meetSet F₄
  have hunion : meetingPerms ({F₁, F₂, F₃, F₄} : Finset (Finset (Fin n))) = U ∪ V := by
    rw [meetingPerms_eq_biUnion, Finset.biUnion_insert, Finset.biUnion_insert,
      Finset.biUnion_insert, Finset.singleton_biUnion, ← Finset.union_assoc]
  have hdisj₁₂ := disjoint_meetSet_of_card_eq_ne hc₁₂ hne₁₂
  have hdisj₃₄ := disjoint_meetSet_of_card_eq_ne hc₃₄ hne₃₄
  have hdisj₁₄ : Disjoint (meetSet F₁) (meetSet F₄) :=
    disjoint_meetSet_of_incomparable hn₁₄ (fun hsub ↦ by have := Finset.card_le_card hsub; omega)
  have hU_card : U.card = 2 * (k.factorial * (r + 1).factorial) := by
    rw [Finset.card_union_of_disjoint hdisj₁₂, card_meetSet, card_meetSet, ← hc₁₂,
      show n - F₁.card = r + 1 by omega]; ring
  have hV_card : V.card = 2 * ((k + 1).factorial * r.factorial) := by
    rw [Finset.card_union_of_disjoint hdisj₃₄, card_meetSet, card_meetSet, ← hc₃₄, hcard,
      show n - (F₁.card + 1) = r by omega]; ring
  have hUV_card : (U ∩ V).card = 3 * (k.factorial * r.factorial) := by
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
        (hdisj₁₂.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.inter_union_distrib_left, Finset.disjoint_iff_inter_eq_empty.mp hdisj₁₄,
      Finset.union_empty, Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
        (hdisj₃₄.mono Finset.inter_subset_right Finset.inter_subset_right),
      card_inter_meetSet_of_ssubset_succ h₁₃ hcard,
      card_inter_meetSet_of_ssubset_succ h₂₃ (hcard.trans (congrArg (· + 1) hc₁₂)),
      card_inter_meetSet_of_ssubset_succ h₂₄
        (hc₃₄.symm.trans (hcard.trans (congrArg (· + 1) hc₁₂))), ← hc₁₂]; ring
  have hid := Finset.card_union_add_card_inter U V
  rw [← hunion, hU_card, hV_card, hUV_card] at hid; rw [show n - F₁.card - 1 = r by omega]
  refine Nat.add_right_cancel (hid.trans ?_)
  rw [Nat.factorial_succ r, Nat.factorial_succ k]; zify [show 1 ≤ 2 * n by omega]
  rw [show (n : ℤ) = k + r + 1 by exact_mod_cast (by omega : n = k + r + 1)]; ring

end ExactShapeCounts

/-! ### 3. Structural Classification of Small Skipless Components -/

section Classification

private lemma card_diff_le_two_of_isSkipless {n : ℕ} {C : Finset (Finset (Fin n))}
    (hskip : IsSkipless C) (hC_le : C.card ≤ 4) {A B : Finset (Fin n)}
    (hA : A ∈ C) (hB : B ∈ C) (hAB : A ⊆ B) : B.card - A.card ≤ 2 := by
  by_contra hgt
  have hsub : diamondInterval A B ⊆ C := fun _ hX ↦ by
    rw [isSkipless_def] at hskip; obtain ⟨hAX, hXB⟩ := mem_diamondInterval_iff.mp hX
    exact hskip hA hB hAX hXB
  have hpow : 2 ^ 3 ≤ (diamondInterval A B).card := by
    rw [card_diamondInterval hAB]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have := Finset.card_le_card hsub; omega

private lemma walk_exists_jump_two {n : ℕ} {C : Finset (Finset (Fin n))}
    (hadj : ∀ {x y : ↥C}, (compGraph C).Adj x y →
      (x.1 ⊂ y.1 ∧ y.1.card = x.1.card + 1) ∨ (y.1 ⊂ x.1 ∧ x.1.card = y.1.card + 1)) (N : ℕ) :
    ∀ {u v : ↥C} (p : (compGraph C).Walk u v), p.length ≤ N → u.1.card + 2 ≤ v.1.card →
      ∃ A ∈ C, ∃ B ∈ C, A ⊆ B ∧ B.card = A.card + 2 := by
  induction N with
  | zero => intro u v p hlen _; cases p with | nil => omega | cons _ _ => simp at hlen
  | succ N ih =>
    intro u v p hlen huv; cases p with
    | nil => omega
    | @cons _ b _ h q =>
      simp only [SimpleGraph.Walk.length_cons] at hlen
      rcases hadj h with ⟨hub, _⟩ | ⟨_, _⟩
      · by_cases hbv : b.1.card + 2 ≤ v.1.card
        · exact ih q (by omega) hbv
        · cases q with
          | nil => omega
          | @cons _ c _ h2 q2 =>
            simp only [SimpleGraph.Walk.length_cons] at hlen
            rcases hadj h2 with ⟨hbc2, _⟩ | ⟨_, _⟩
            · exact ⟨u.1, u.2, c.1, c.2, (hub.trans hbc2).le, by omega⟩
            · exact ih q2 (by omega) (by omega)
      · exact ih q (by omega) (by omega)

private lemma exists_neighbor_of_two_le {n : ℕ} {C : Finset (Finset (Fin n))}
    (hC_conn : (compGraph C).Preconnected) (hC_ge : 2 ≤ C.card) (x : ↥C) :
    ∃ y : ↥C, (compGraph C).Adj x y := by
  have hne : ∃ z ∈ C, z ≠ x.1 := by
    by_contra h; push Not at h
    have := Finset.card_le_card (fun z hz ↦ Finset.mem_singleton.mpr (h z hz) : C ⊆ {x.1})
    simp only [Finset.card_singleton] at this; omega
  obtain ⟨z, hz, hzx⟩ := hne; obtain ⟨p⟩ := hC_conn x ⟨z, hz⟩
  cases p with | nil => exact absurd rfl hzx | @cons _ y _ hadj _ => exact ⟨y, hadj⟩

private lemma not_c4_two_layers {n : ℕ} {G₁ G₂ G₃ G₄ : Finset (Fin n)} {k : ℕ}
    (hne₁₂ : G₁ ≠ G₂) (hne₃₄ : G₃ ≠ G₄) (hc₁ : G₁.card = k) (hc₂ : G₂.card = k)
    (hc₃ : G₃.card = k + 1) (hc₄ : G₄.card = k + 1)
    (h₁₃ : G₁ ⊆ G₃) (h₂₃ : G₂ ⊆ G₃) (h₂₄ : G₂ ⊆ G₄) (h₁₄ : G₁ ⊆ G₄) : False := by
  have h12not : ¬ G₂ ⊆ G₁ := fun h ↦ hne₁₂ (Finset.eq_of_subset_of_card_le h (by omega)).symm
  have hlt : k < (G₁ ∪ G₂).card := hc₁ ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_union_left, fun h ↦ h12not (h ▸ Finset.subset_union_right)⟩)
  exact hne₃₄ ((Finset.eq_of_subset_of_card_le (Finset.union_subset h₁₃ h₂₃) (by omega)).symm.trans
    (Finset.eq_of_subset_of_card_le (Finset.union_subset h₁₄ h₂₄) (by omega)))

private lemma two_two_disconnected_absurd {n k : ℕ} {C : Finset (Finset (Fin n))}
    (hC_conn : (compGraph C).Preconnected)
    (hadj_AB : ∀ {x y : ↥C}, (compGraph C).Adj x y →
      (x.1.card = k ∧ y.1.card = k + 1 ∧ x.1 ⊂ y.1) ∨
        (y.1.card = k ∧ x.1.card = k + 1 ∧ y.1 ⊂ x.1))
    {a₁ a₂ b₁ b₂ : Finset (Fin n)} (ha₁C : a₁ ∈ C) (ha₂C : a₂ ∈ C)
    (hC4 : C = {a₁, a₂, b₁, b₂}) (hne₁₂ : a₁ ≠ a₂) (hc₁ : a₁.card = k) (hc₂ : a₂.card = k)
    (hc₃ : b₁.card = k + 1) (hc₄ : b₂.card = k + 1) (hn₂₃ : ¬ a₂ ⊂ b₁) (hn₁₄ : ¬ a₁ ⊂ b₂) :
    False := by
  have hclose : ∀ {u v : ↥C}, (u.1 = a₁ ∨ u.1 = b₁) → (compGraph C).Adj u v →
      v.1 = a₁ ∨ v.1 = b₁ := fun {u v} hu hadj ↦ by
    have hm : v.1 ∈ ({a₁, a₂, b₁, b₂} : Finset (Finset (Fin n))) := hC4 ▸ v.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hu with hu | hu <;> rcases hadj_AB hadj with ⟨h1, h2, hss⟩ | ⟨h1, h2, hss⟩ <;>
      rcases hm with hv | hv | hv | hv <;> simp only [hu, hv] at h1 h2 hss <;>
      first | omega | exact Or.inl hv | exact Or.inr hv |
        exact absurd hss hn₁₄ | exact absurd hss hn₂₃
  have hwalk : ∀ {u v : ↥C} (p : (compGraph C).Walk u v),
      u.1 = a₁ ∨ u.1 = b₁ → v.1 = a₁ ∨ v.1 = b₁ := fun p hu ↦ by
    induction p with | nil => exact hu | cons hadj _ ih => exact ih (hclose hu hadj)
  obtain ⟨p⟩ := hC_conn ⟨a₁, ha₁C⟩ ⟨a₂, ha₂C⟩
  rcases hwalk p (Or.inl rfl) with h | h
  · exact hne₁₂ h.symm
  · have := congrArg Finset.card h; dsimp only at this; omega

end Classification

/-! ### 4. Unified Pure-`ℕ` Component Lower Bound and Main Theorem -/

section LowerBounds

private lemma factorial_mul_factorial_middle_le (m : ℕ) {a b : ℕ} (hab : a + b = m) :
    (m / 2).factorial * (m - m / 2).factorial ≤ a.factorial * b.factorial := by
  have hm := Nat.div_le_self m 2
  have h1 := Nat.choose_mul_factorial_mul_factorial hm
  have h2 := Nat.choose_mul_factorial_mul_factorial (show a ≤ m by omega)
  rw [show m - a = b by omega] at h2; rw [mul_assoc] at h1 h2
  exact Nat.le_of_mul_le_mul_left
    ((h1.trans h2.symm) ▸ Nat.mul_le_mul_right _ (Nat.choose_le_middle a m)) (Nat.choose_pos hm)

private lemma two_mul_half_of_even {n : ℕ} (heven : Even n) : 2 * (n / 2) = n := by
  rcases heven with ⟨h, rfl⟩; omega

private lemma n_mul_pred_half_fac {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    n * (n / 2 - 1).factorial = 2 * (n / 2).factorial := by
  rcases heven with ⟨r, rfl⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [show (m.succ + m.succ) / 2 = m + 1 by omega, Nat.add_sub_cancel,
    Nat.factorial_succ m, Nat.succ_eq_add_one]; ring

private lemma mid_fac_sq_le {n k : ℕ} (heven : Even n) (hk : k ≤ n) :
    (n / 2).factorial * (n / 2).factorial ≤ k.factorial * (n - k).factorial := by
  have h2 := two_mul_half_of_even heven
  have h := factorial_mul_factorial_middle_le n (a := k) (b := n - k) (by omega)
  rwa [show n - n / 2 = n / 2 by omega] at h

private lemma mid_fac_pred_mul_le {n k : ℕ} (hn : 2 ≤ n) (heven : Even n) (hk : k + 1 ≤ n) :
    (n / 2 - 1).factorial * (n / 2).factorial ≤ k.factorial * (n - k - 1).factorial := by
  have h2 := two_mul_half_of_even heven
  have h := factorial_mul_factorial_middle_le (n - 1) (a := k) (b := n - k - 1) (by omega)
  rwa [show (n - 1) / 2 = n / 2 - 1 by omega, show n - 1 - (n / 2 - 1) = n / 2 by omega] at h

private lemma mid_fac_pred_sq_le {n k : ℕ} (hn : 2 ≤ n) (heven : Even n) (hk : k + 2 ≤ n) :
    (n / 2 - 1).factorial * (n / 2 - 1).factorial ≤ k.factorial * (n - k - 2).factorial := by
  have h2 := two_mul_half_of_even heven
  have h := factorial_mul_factorial_middle_le (n - 2) (a := k) (b := n - k - 2) (by omega)
  rwa [show (n - 2) / 2 = n / 2 - 1 by omega, show n - 2 - (n / 2 - 1) = n / 2 - 1 by omega] at h

private lemma bound_singleton {n k : ℕ} (hn : 2 ≤ n) (heven : Even n) (hk : k ≤ n) :
    1 * (n * (n - 1)) * (n / 2 - 1).factorial ^ 2 ≤ 4 * (k.factorial * (n - k).factorial) := by
  have hHM := n_mul_pred_half_fac hn heven; let M := (n / 2 - 1).factorial
  calc 1 * (n * (n - 1)) * M ^ 2 ≤ (n * M) ^ 2 := by
        rw [one_mul, mul_pow, sq, sq]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    _ = 4 * ((n / 2).factorial * (n / 2).factorial) := by rw [hHM]; ring
    _ ≤ _ := Nat.mul_le_mul_left 4 (mid_fac_sq_le heven hk)

private lemma bound_star {n k s : ℕ} (hn : 2 ≤ n) (heven : Even n) (hk : k + 1 ≤ n)
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    (s + 1) * (n * (n - 1)) * (n / 2 - 1).factorial ^ 2 ≤
      4 * ((s - 1) * k.factorial * (n - k).factorial +
        k.factorial * (n - k - 1).factorial * (n + 1 - s)) := by
  have hHM := n_mul_pred_half_fac hn heven; let M := (n / 2 - 1).factorial
  have hcoeff : (s + 1) * (n * (n - 1)) ≤ (s - 1) * (n * n) + 2 * n * (n + 1 - s) := by
    zify [hs1, show 1 ≤ n by omega, show s ≤ n + 1 by omega]; nlinarith
  calc (s + 1) * (n * (n - 1)) * M ^ 2
      ≤ (s - 1) * (n * M) ^ 2 + 2 * (n * M) * M * (n + 1 - s) :=
        (Nat.mul_le_mul_right _ hcoeff).trans_eq (by rw [sq]; ring)
    _ = 4 * ((s - 1) * ((n / 2).factorial * (n / 2).factorial) +
          M * (n / 2).factorial * (n + 1 - s)) := by rw [hHM]; ring
    _ ≤ 4 * ((s - 1) * (k.factorial * (n - k).factorial) +
          k.factorial * (n - k - 1).factorial * (n + 1 - s)) :=
        Nat.mul_le_mul_left 4 (Nat.add_le_add
          (Nat.mul_le_mul_left _ (mid_fac_sq_le heven (by omega)))
          (Nat.mul_le_mul_right _ (mid_fac_pred_mul_le hn heven hk)))
    _ = _ := by ring

private lemma bound_diamond {n k : ℕ} (hn : 2 ≤ n) (heven : Even n) (hk : k + 2 ≤ n) :
    4 * (n * (n - 1)) * (n / 2 - 1).factorial ^ 2 ≤
      4 * (n * (n - 1) * k.factorial * (n - k - 2).factorial) := by
  calc 4 * (n * (n - 1)) * (n / 2 - 1).factorial ^ 2
      = 4 * (n * (n - 1)) * ((n / 2 - 1).factorial * (n / 2 - 1).factorial) := by rw [sq]
    _ ≤ 4 * (n * (n - 1)) * (k.factorial * (n - k - 2).factorial) :=
        Nat.mul_le_mul_left _ (mid_fac_pred_sq_le hn heven hk)
    _ = _ := by ring

private lemma bound_p4 {n k : ℕ} (hn : 2 ≤ n) (heven : Even n) (hk : k + 1 ≤ n) :
    4 * (n * (n - 1)) * (n / 2 - 1).factorial ^ 2 ≤
      4 * (k.factorial * (n - k - 1).factorial * (2 * n - 1)) := by
  have hHM := n_mul_pred_half_fac hn heven; let M := (n / 2 - 1).factorial
  have hcoeff : 4 * (n * (n - 1)) ≤ 2 * n * (2 * n - 1) := by
    zify [show 1 ≤ n by omega, show 1 ≤ 2 * n by omega]; nlinarith
  calc 4 * (n * (n - 1)) * M ^ 2 ≤ 2 * (n * M) * M * (2 * n - 1) :=
        (Nat.mul_le_mul_right _ hcoeff).trans_eq (by rw [sq]; ring)
    _ = 4 * (M * (n / 2).factorial * (2 * n - 1)) := by rw [hHM]; ring
    _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (mid_fac_pred_mul_le hn heven hk))

private lemma other_mem_of_card_two {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : S.card = 2) {x : α} (hx : x ∈ S) : ∃ y ∈ S, x ≠ y ∧ S = {x, y} := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx, hS])
  have hye : y ∈ S.erase x := hy ▸ Finset.mem_singleton_self y
  exact ⟨y, Finset.erase_subset _ _ hye, (Finset.mem_erase.mp hye).1.symm,
    by rw [← Finset.insert_erase hx, hy]⟩

private lemma four_mul_two_layers_ge {n k : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {C : Finset (Finset (Fin n))} (hC_le : C.card ≤ 4) (hC_conn : (compGraph C).Preconnected)
    (hlayers : ∀ F ∈ C, F.card = k ∨ F.card = k + 1)
    (hA_ne : (C.filter (fun F ↦ F.card = k)).Nonempty)
    (hBA_le : (C.filter (fun F ↦ F.card = k + 1)).card ≤ (C.filter (fun F ↦ F.card = k)).card) :
    C.card * (n * (n - 1)) * (n / 2 - 1).factorial ^ 2 ≤ 4 * (meetingPerms C).card := by
  let A := C.filter (fun F ↦ F.card = k); let B := C.filter (fun F ↦ F.card = k + 1)
  change A.Nonempty at hA_ne; change B.card ≤ A.card at hBA_le
  have hAB_union : A ∪ B = C := by
    ext F; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hF ↦ (hlayers F hF).elim (fun hc ↦ Or.inl ⟨hF, hc⟩) (fun hc ↦ Or.inr ⟨hF, hc⟩)⟩
  have hcard_sum : A.card + B.card = C.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun F h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega), hAB_union]
  have hadj_AB : ∀ {x y : ↥C}, (compGraph C).Adj x y →
      (x.1.card = k ∧ y.1.card = k + 1 ∧ x.1 ⊂ y.1) ∨
        (y.1.card = k ∧ x.1.card = k + 1 ∧ y.1 ⊂ x.1) := fun {x y} hadj ↦ by
    obtain ⟨hne, hsub⟩ := compGraph_adj_iff.mp hadj
    have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    rcases hsub with h | h
    · have := Finset.card_lt_card (lt_of_le_of_ne h hne')
      rcases hlayers x.1 x.2 with hx | hx <;> rcases hlayers y.1 y.2 with hy | hy <;>
        first | omega | exact Or.inl ⟨hx, hy, lt_of_le_of_ne h hne'⟩
    · have := Finset.card_lt_card (lt_of_le_of_ne h hne'.symm)
      rcases hlayers x.1 x.2 with hx | hx <;> rcases hlayers y.1 y.2 with hy | hy <;>
        first | omega | exact Or.inr ⟨hy, hx, lt_of_le_of_ne h hne'.symm⟩
  have hnbA : ∀ F ∈ A, 2 ≤ C.card → ∃ G ∈ B, F ⊂ G := fun F hFA hge2 ↦ by
    obtain ⟨y, hadj⟩ := exists_neighbor_of_two_le hC_conn hge2 ⟨F, (Finset.mem_filter.mp hFA).1⟩
    have hFc := (Finset.mem_filter.mp hFA).2
    rcases hadj_AB hadj with ⟨_, hyc, hxy⟩ | ⟨_, hxc, _⟩ <;>
      first | exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hyc⟩, hxy⟩ | (dsimp only at hxc; omega)
  have hnbB : ∀ G ∈ B, 2 ≤ C.card → ∃ F ∈ A, F ⊂ G := fun G hGB hge2 ↦ by
    obtain ⟨y, hadj⟩ := exists_neighbor_of_two_le hC_conn hge2 ⟨G, (Finset.mem_filter.mp hGB).1⟩
    have hGc := (Finset.mem_filter.mp hGB).2
    rcases hadj_AB hadj with ⟨hxc, _, _⟩ | ⟨hyc, _, hyx⟩ <;>
      first | (dsimp only at hxc; omega) | exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hyc⟩, hyx⟩
  have hA_pos := hA_ne.card_pos
  rcases (by omega : B.card = 0 ∨ B.card = 1 ∨ (A.card = 2 ∧ B.card = 2)) with
    hB0 | hB1 | ⟨hA2, hB2⟩
  · have hB_emp : B = ∅ := Finset.card_eq_zero.mp hB0
    have hA1 : A.card = 1 := by
      by_contra hne1; obtain ⟨F, hF⟩ := hA_ne
      obtain ⟨G, hGB, _⟩ := hnbA F hF (by omega); simp [hB_emp] at hGB
    obtain ⟨F, hF⟩ := Finset.card_eq_one.mp hA1
    rw [show C = {F} by rw [← hAB_union, hB_emp, Finset.union_empty, hF],
      Finset.card_singleton, card_meetingPerms_singleton]
    exact bound_singleton hn heven (by simpa using F.card_le_univ)
  · obtain ⟨G, hG⟩ := Finset.card_eq_one.mp hB1
    have hGc : G.card = k + 1 := (Finset.mem_filter.mp (hG ▸ Finset.mem_singleton_self G : G ∈ B)).2
    have hkn : k + 1 ≤ n := by have := G.card_le_univ; simp only [Fintype.card_fin] at this; omega
    have hsubG : ∀ F ∈ A, F ⊂ G := fun F hFA ↦
      let ⟨G', hG'B, hFG'⟩ := hnbA F hFA (by omega); (Finset.mem_singleton.mp (hG ▸ hG'B)) ▸ hFG'
    rw [← hcard_sum, hB1, show C = insert G A by rw [← hAB_union, hG]; ext X; simp,
      card_meetingPerms_star hA_ne (by omega) (fun F hF ↦ (Finset.mem_filter.mp hF).2) hGc hsubG]
    exact bound_star hn heven hkn hA_pos (by omega)
  · obtain ⟨F₃, F₄, hne₃₄, hF₃₄⟩ := Finset.card_eq_two.mp hB2
    have hF₃B : F₃ ∈ B := hF₃₄ ▸ Finset.mem_insert_self _ _
    have hF₄B : F₄ ∈ B := hF₃₄ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hF₃c := (Finset.mem_filter.mp hF₃B).2; have hF₄c := (Finset.mem_filter.mp hF₄B).2
    have hdeg2 : ∃ G₃ G₄, B = {G₃, G₄} ∧ G₃ ≠ G₄ ∧ G₃ ∈ B ∧ G₄ ∈ B ∧ ∀ a ∈ A, a ⊂ G₃ := by
      by_cases h3 : ∀ a ∈ A, a ⊂ F₃
      · exact ⟨F₃, F₄, hF₃₄, hne₃₄, hF₃B, hF₄B, h3⟩
      · by_cases h4 : ∀ a ∈ A, a ⊂ F₄
        · exact ⟨F₄, F₃, hF₃₄.trans (Finset.pair_comm F₃ F₄), hne₃₄.symm, hF₄B, hF₃B, h4⟩
        · exfalso; obtain ⟨a, haA, ha₃⟩ := hnbB F₃ hF₃B (by omega)
          obtain ⟨a', ha'A, haa', hA_eq⟩ := other_mem_of_card_two hA2 haA
          have hna : ∀ {b u v : Finset (Fin n)}, A = {u, v} → (¬ ∀ z ∈ A, z ⊂ b) →
              u ⊂ b → ¬ v ⊂ b := fun hAuv hnb hu hv ↦ hnb fun z hz ↦ by
            rw [hAuv, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hna'₃ : ¬ a' ⊂ F₃ := hna hA_eq h3 ha₃
          obtain ⟨G', hG'B, ha'G'⟩ := hnbA a' ha'A (by omega)
          have ha'₄ : a' ⊂ F₄ := by
            rw [hF₃₄, Finset.mem_insert, Finset.mem_singleton] at hG'B
            exact hG'B.elim (fun h ↦ absurd (h ▸ ha'G') hna'₃) (· ▸ ha'G')
          have hC4 : C = {a, a', F₃, F₄} := by
            rw [← hAB_union, hA_eq, hF₃₄]; ext X
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
          exact two_two_disconnected_absurd hC_conn hadj_AB (Finset.mem_filter.mp haA).1
            (Finset.mem_filter.mp ha'A).1 hC4 haa' (Finset.mem_filter.mp haA).2
            (Finset.mem_filter.mp ha'A).2 hF₃c hF₄c hna'₃
            (hna (hA_eq.trans (Finset.pair_comm a a')) h4 ha'₄)
    obtain ⟨G₃, G₄, hB_eq, hG₃₄_ne, hG₃B, hG₄B, hAG₃⟩ := hdeg2
    have hG₃c := (Finset.mem_filter.mp hG₃B).2; have hG₄c := (Finset.mem_filter.mp hG₄B).2
    obtain ⟨y, hyA, hyG₄⟩ := hnbB G₄ hG₄B (by omega)
    obtain ⟨x, hxA, hyx, hA_eq⟩ := other_mem_of_card_two hA2 hyA
    have hxc := (Finset.mem_filter.mp hxA).2; have hyc := (Finset.mem_filter.mp hyA).2
    have hnxG₄ : ¬ x ⊆ G₄ := fun h ↦ not_c4_two_layers hyx.symm hG₃₄_ne hxc hyc hG₃c hG₄c
      (hAG₃ x hxA).le (hAG₃ y hyA).le hyG₄.le h
    have hC_eq : C = {x, y, G₃, G₄} := by
      rw [← hAB_union, hA_eq, Finset.pair_comm, hB_eq]; ext X
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hkn : x.card + 1 ≤ n := by
      have := G₃.card_le_univ; simp only [Fintype.card_fin] at this; omega
    rw [← hcard_sum, hA2, hB2, hC_eq, card_meetingPerms_p4 hyx.symm (hxc.trans hyc.symm)
      (hG₃c.trans hG₄c.symm) (hAG₃ x hxA) (hAG₃ y hyA) hyG₄ hnxG₄ (by omega)]
    exact bound_p4 hn heven hkn

private lemma four_mul_two_layers {n k : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {C : Finset (Finset (Fin n))} (hC_le : C.card ≤ 4) (hC_conn : (compGraph C).Preconnected)
    (hA_min : ∃ F ∈ C, F.card = k) (hlayers : ∀ F ∈ C, F.card = k ∨ F.card = k + 1) :
    C.card * (n * (n - 1)) * (n / 2 - 1).factorial ^ 2 ≤ 4 * (meetingPerms C).card := by
  let A := C.filter (fun F ↦ F.card = k); let B := C.filter (fun F ↦ F.card = k + 1)
  have hA_ne : A.Nonempty := let ⟨F, hF, hc⟩ := hA_min; ⟨F, Finset.mem_filter.mpr ⟨hF, hc⟩⟩
  by_cases hBA : B.card ≤ A.card
  · exact four_mul_two_layers_ge hn heven hC_le hC_conn hlayers hA_ne hBA
  · obtain ⟨F_B, hFB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hFB_card : F_B.card = k + 1 := (Finset.mem_filter.mp hFB).2
    have hk_le : k + 1 ≤ n := by
      have := F_B.card_le_univ; simp only [Fintype.card_fin] at this; omega
    let C' := C.image compl
    have hC'_card : C'.card = C.card := Finset.card_image_of_injective C compl_injective
    have hC'_conn : (compGraph C').Preconnected := fun x y ↦ by
      obtain ⟨X, hXC, hx⟩ := Finset.mem_image.mp x.2; obtain ⟨Y, hYC, hy⟩ := Finset.mem_image.mp y.2
      obtain ⟨p⟩ := hC_conn ⟨X, hXC⟩ ⟨Y, hYC⟩
      let φ : compGraph C →g compGraph C' :=
        { toFun := fun u ↦ ⟨u.1ᶜ, Finset.mem_image_of_mem compl u.2⟩
          map_rel' := fun hadj ↦ let ⟨hne, hsub⟩ := compGraph_adj_iff.mp hadj
            compGraph_adj_iff.mpr ⟨fun e ↦ hne (Subtype.ext (compl_injective (Subtype.mk.inj e))),
              hsub.elim (fun h ↦ Or.inr (compl_subset_compl.mpr h))
                (fun h ↦ Or.inl (compl_subset_compl.mpr h))⟩ }
      exact (Subtype.ext hx : φ ⟨X, hXC⟩ = x) ▸ (Subtype.ext hy : φ ⟨Y, hYC⟩ = y) ▸
        p.reachable.map φ
    let k' := n - k - 1
    have hlayers' : ∀ G ∈ C', G.card = k' ∨ G.card = k' + 1 := fun G hG ↦ by
      obtain ⟨F, hFC, rfl⟩ := Finset.mem_image.mp hG; rw [Finset.card_compl, Fintype.card_fin]
      rcases hlayers F hFC with hc | hc <;> dsimp only [k'] <;> omega
    have hcard_swap : ∀ (c : ℕ) (S : Finset (Finset (Fin n))),
        (∀ F ∈ C, F ∈ S ↔ F.card = n - c) → S ⊆ C → c ≤ n →
        (C'.filter (fun G ↦ G.card = c)).card = S.card := fun c S hiff hSC hc ↦
      (Finset.card_bij (fun F _ ↦ Fᶜ) (fun F hFS ↦ by
          have hFC := hSC hFS; have hFn : F.card ≤ n := by simpa using F.card_le_univ
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem compl hFC, by
            rw [Finset.card_compl, Fintype.card_fin, (hiff F hFC).mp hFS]; omega⟩)
        (fun _ _ _ _ h ↦ compl_injective h) (fun G hG ↦ by
          obtain ⟨hGC', hGc⟩ := Finset.mem_filter.mp hG
          obtain ⟨F, hFC, rfl⟩ := Finset.mem_image.mp hGC'
          have hFn : F.card ≤ n := by simpa using F.card_le_univ
          rw [Finset.card_compl, Fintype.card_fin] at hGc
          exact ⟨F, (hiff F hFC).mpr (by omega), rfl⟩)).symm
    have hA'_ne : (C'.filter (fun G ↦ G.card = k')).Nonempty :=
      ⟨F_Bᶜ, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem compl (Finset.mem_filter.mp hFB).1, by
        rw [Finset.card_compl, Fintype.card_fin, hFB_card]; dsimp only [k']; omega⟩⟩
    have hBA' : (C'.filter (fun G ↦ G.card = k' + 1)).card ≤
        (C'.filter (fun G ↦ G.card = k')).card := by
      rw [hcard_swap k' B (fun F hF ↦ by
            simp only [B, Finset.mem_filter, hF, true_and]; dsimp only [k']; omega)
          (Finset.filter_subset _ _) (by dsimp only [k']; omega),
        hcard_swap (k' + 1) A (fun F hF ↦ by
            simp only [A, Finset.mem_filter, hF, true_and]; dsimp only [k']; omega)
          (Finset.filter_subset _ _) (by dsimp only [k']; omega)]; omega
    have hres := four_mul_two_layers_ge hn heven (hC'_card ▸ hC_le) hC'_conn hlayers' hA'_ne hBA'
    rwa [hC'_card, card_meetingPerms_compl] at hres

/-- Unified pure-$\mathbb{N}$ lower bound on `meetingPerms C` for any nonempty connected
skipless component `C` of cardinality at most `4` (`condsperner.tex:863-872`). -/
theorem four_mul_card_meetingPerms_ge_of_skipless {n : ℕ} (heven : Even n)
    {C : Finset (Finset (Fin n))} (hC_ne : C.Nonempty) (hC_le : C.card ≤ 4)
    (hC_conn : (compGraph C).Preconnected) (hC_skip : IsSkipless C) :
    C.card * (n * (n - 1)) * (n / 2 - 1).factorial ^ 2 ≤ 4 * (meetingPerms C).card := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : 2 ≤ n := by rcases heven with ⟨r, rfl⟩; omega
    by_cases hjump : ∃ A ∈ C, ∃ B ∈ C, A ⊆ B ∧ B.card = A.card + 2
    · obtain ⟨A, hA, B, hB, hAB, hcard⟩ := hjump
      have hsub : diamondInterval A B ⊆ C := fun _ hX ↦ by
        rw [isSkipless_def] at hC_skip; obtain ⟨hAX, hXB⟩ := mem_diamondInterval_iff.mp hX
        exact hC_skip hA hB hAX hXB
      have hdiam_card : (diamondInterval A B).card = 4 := by
        rw [card_diamondInterval hAB, hcard, Nat.add_sub_cancel_left]; decide
      have hkn : A.card + 2 ≤ n := by
        have := B.card_le_univ; simp only [Fintype.card_fin] at this; omega
      rw [(Finset.eq_of_subset_of_card_le hsub (by omega)).symm, hdiam_card,
        card_meetingPerms_diamond hAB hcard]; exact bound_diamond hn heven hkn
    · have hstep : ∀ {u v : ↥C}, u.1 ⊆ v.1 → u ≠ v →
          u.1 ⊂ v.1 ∧ v.1.card = u.1.card + 1 := fun {u v} huv hne ↦ by
        have hne' : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
        have := Finset.card_lt_card (lt_of_le_of_ne huv hne')
        have := card_diff_le_two_of_isSkipless hC_skip hC_le u.2 v.2 huv
        have : v.1.card ≠ u.1.card + 2 := fun h ↦ hjump ⟨u.1, u.2, v.1, v.2, huv, h⟩
        exact ⟨lt_of_le_of_ne huv hne', by omega⟩
      have hadj_diff : ∀ {x y : ↥C}, (compGraph C).Adj x y →
          (x.1 ⊂ y.1 ∧ y.1.card = x.1.card + 1) ∨ (y.1 ⊂ x.1 ∧ x.1.card = y.1.card + 1) :=
        fun hadj ↦ let ⟨hne, hsub⟩ := compGraph_adj_iff.mp hadj
          hsub.elim (fun h ↦ Or.inl (hstep h hne)) (fun h ↦ Or.inr (hstep h hne.symm))
      obtain ⟨F₀, hF₀, hF₀_min⟩ := C.exists_min_image Finset.card hC_ne
      refine four_mul_two_layers hn heven hC_le hC_conn ⟨F₀, hF₀, rfl⟩ fun F hF ↦ ?_
      have hge := hF₀_min F hF
      have hlt2 : F.card < F₀.card + 2 := by
        by_contra hnot; obtain ⟨p⟩ := hC_conn ⟨F₀, hF₀⟩ ⟨F, hF⟩
        exact hjump (walk_exists_jump_two hadj_diff p.length p le_rfl (by dsimp only; omega))
      omega

private lemma isSkipless_compFinset {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hskip : IsSkipless ℱ) (C : (compGraph ℱ).ConnectedComponent) :
    IsSkipless (compFinset ℱ C) := by
  rw [isSkipless_def] at hskip ⊢; intro X Y Z hX hZ hXY hYZ
  obtain ⟨hXℱ, hcX⟩ := mem_compFinset_iff.mp hX; obtain ⟨hZℱ, _⟩ := mem_compFinset_iff.mp hZ
  have hYℱ : Y ∈ ℱ := hskip hXℱ hZℱ hXY hYZ
  refine mem_compFinset_iff.mpr ⟨hYℱ, ?_⟩
  by_cases hXY_eq : X = Y
  · exact hXY_eq ▸ hcX
  · exact (SimpleGraph.ConnectedComponent.sound (compGraph_adj_iff.mpr
      ⟨fun h ↦ hXY_eq (Subtype.mk.inj h), Or.inl hXY⟩).reachable).symm.trans hcX

private lemma preconnected_compFinset {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (C : (compGraph ℱ).ConnectedComponent) : (compGraph (compFinset ℱ C)).Preconnected := by
  have hreach : ∀ {u v : ↥ℱ} (p : (compGraph ℱ).Walk u v)
      (hu : (compGraph ℱ).connectedComponentMk u = C),
      (compGraph (compFinset ℱ C)).Reachable ⟨u.1, mem_compFinset_iff.mpr ⟨u.2, hu⟩⟩
        ⟨v.1, mem_compFinset_iff.mpr
          ⟨v.2, (SimpleGraph.ConnectedComponent.sound p.reachable).symm.trans hu⟩⟩ := by
    intro u v p hu; induction p with
    | nil => exact .refl _
    | @cons a b _ hadj _ ih =>
      have hb := (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hu
      have hc := compGraph_adj_iff.mp hadj
      exact (compGraph_adj_iff.mpr ⟨fun e ↦ hc.1 (Subtype.ext (Subtype.mk.inj e)), hc.2⟩ :
        (compGraph (compFinset ℱ C)).Adj ⟨a.1, mem_compFinset_iff.mpr ⟨a.2, hu⟩⟩
          ⟨b.1, mem_compFinset_iff.mpr ⟨b.2, hb⟩⟩).reachable.trans (ih hb)
  intro x y; obtain ⟨_, hcx⟩ := mem_compFinset_iff.mp x.2
  obtain ⟨_, hcy⟩ := mem_compFinset_iff.mp y.2
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hcx.trans hcy.symm); exact hreach p hcx

/-- **Main Theorem (Case `k = 2`, even `n`)** (`condsperner.tex:757-881`):
if `n` is even and every connected component of the comparability graph $G_{\mathcal{F}}$ of
$\mathcal{F} \subseteq 2^{[n]}$ has cardinality at most $4$, then
$|\mathcal{F}| \le 4 \binom{n - 2}{n / 2 - 1}$. -/
theorem case_two_even {n : ℕ} (heven : Even n) {ℱ : Finset (Finset (Fin n))}
    (hcomp : hasMaxComponentOrder ℱ 4) : ℱ.card ≤ 4 * (n - 2).choose (n / 2 - 1) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ((Finset.card_le_univ ℱ).trans_eq (by decide :
      (Finset.univ : Finset (Finset (Fin 0))).card = 1)).trans (by decide)
  · have hn : 2 ≤ n := by rcases heven with ⟨r, rfl⟩; omega
    have h2 := two_mul_half_of_even heven
    obtain ⟨ℱ₀, hℱ₀_skip, hℱ₀_comp, hℱ₀_card⟩ :=
      exists_isSkipless_hasMaxComponentOrder_card_eq_la (n := n) (t := 4) (by decide)
    let s : Finset (compGraph ℱ₀).ConnectedComponent :=
      ℱ₀.attach.image fun x ↦ (compGraph ℱ₀).connectedComponentMk x
    have hunion : s.biUnion (compFinset ℱ₀) = ℱ₀ := by
      ext F; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, s, mem_compFinset_iff]
      exact ⟨fun ⟨_, _, hF, _⟩ ↦ hF,
        fun hF ↦ ⟨(compGraph ℱ₀).connectedComponentMk ⟨F, hF⟩, ⟨F, hF, rfl⟩, hF, rfl⟩⟩
    have hℱ₀_sum : ℱ₀.card = ∑ C ∈ s, (compFinset ℱ₀ C).card := by
      conv_lhs => rw [← hunion]
      exact Finset.card_biUnion fun _ _ _ _ hne ↦ compFinset_disjoint ℱ₀ hne
    have hmeet_sum : ∑ C ∈ s, (meetingPerms (compFinset ℱ₀ C)).card ≤ n.factorial := by
      rw [← Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_meetingPerms_compFinset ℱ₀ hne]
      exact (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_perm, Fintype.card_fin])
    have hbound : ℱ₀.card * (n * (n - 1)) * (n / 2 - 1).factorial ^ 2 ≤ 4 * n.factorial := by
      calc ℱ₀.card * (n * (n - 1)) * (n / 2 - 1).factorial ^ 2
          = ∑ C ∈ s, (compFinset ℱ₀ C).card * (n * (n - 1)) * (n / 2 - 1).factorial ^ 2 := by
            rw [hℱ₀_sum, Finset.sum_mul, Finset.sum_mul]
        _ ≤ ∑ C ∈ s, 4 * (meetingPerms (compFinset ℱ₀ C)).card :=
            Finset.sum_le_sum fun C _ ↦ four_mul_card_meetingPerms_ge_of_skipless heven
              (compFinset_nonempty ℱ₀ C) ((hasMaxComponentOrder_iff_card_compFinset.mp hℱ₀_comp) C)
              (preconnected_compFinset C) (isSkipless_compFinset hℱ₀_skip C)
        _ = 4 * ∑ C ∈ s, (meetingPerms (compFinset ℱ₀ C)).card := by rw [← Finset.mul_sum]
        _ ≤ 4 * n.factorial := Nat.mul_le_mul_left 4 hmeet_sum
    have hch : (n - 2).choose (n / 2 - 1) * (n / 2 - 1).factorial ^ 2 = (n - 2).factorial := by
      have hm := Nat.choose_mul_factorial_mul_factorial (by omega : n / 2 - 1 ≤ n - 2)
      rwa [show (n - 2) - (n / 2 - 1) = n / 2 - 1 by omega, mul_assoc, ← sq] at hm
    have hfac_eq : n.factorial =
        (n * (n - 1)) * (n / 2 - 1).factorial ^ 2 * (n - 2).choose (n / 2 - 1) := by
      rw [← Nat.mul_factorial_pred (by omega : n ≠ 0),
        ← Nat.mul_factorial_pred (by omega : n - 1 ≠ 0),
        show n - 1 - 1 = n - 2 by omega, ← hch]; ring
    have hpos : 0 < (n * (n - 1)) * (n / 2 - 1).factorial ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos (Nat.factorial_pos _) 2)
    have hmul_le : ℱ₀.card * ((n * (n - 1)) * (n / 2 - 1).factorial ^ 2) ≤
        (4 * (n - 2).choose (n / 2 - 1)) * ((n * (n - 1)) * (n / 2 - 1).factorial ^ 2) := by
      calc _ = ℱ₀.card * (n * (n - 1)) * (n / 2 - 1).factorial ^ 2 := by ring
        _ ≤ 4 * n.factorial := hbound
        _ = _ := by rw [hfac_eq]; ring
    exact (hℱ₀_card.symm ▸ card_le_la hcomp).trans (Nat.le_of_mul_le_mul_right hmul_le hpos)

end LowerBounds

end Papers.arxiv_2411_07985
